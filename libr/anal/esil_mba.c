/* radare - LGPL - Copyright 2026 */

#include <r_anal_priv.h>

#define MBA_NODES 256
#define MBA_TERMS 256
#define MBA_CUT 16
#define MBA_PACKED_INPUTS 6
#define MBA_PACKED_MIN_OPS 8
#define MBA_PRODUCTS 4096
#define MBA_STACK 32
#define MBA_REG_NAME 16
#define MBA_REG_BITS 7
#define MBA_REGS 48
#define MBA_STEPS 512
#define MBA_PROJECT_STEPS 4096
#define MBA_BRANCH_BITS 3
#define MBA_PATHS (1 << MBA_BRANCH_BITS)
#if defined(__GNUC__) || defined(__clang__)
#define MBA_NOINLINE __attribute__((noinline))
#define MBA_COLD __attribute__((cold,noinline))
#else
#define MBA_NOINLINE
#define MBA_COLD
#endif

typedef struct {
	const RRegItem *item;
	ut64 overlaps, covers;
	ut16 value, initial;
	ut8 word, length;
	bool written;
} MbaReg;

typedef struct {
	union {
		ut64 literal;
		const char *input;
	};
	ut16 a, b, next;
	ut8 cost;
	char op;
} MbaNode;

// The fallback projects the operand stack, retaining the original token order.
// Register names are resolved at consumption, not when pushed onto the stack.
typedef enum {
	MBA_VALUE, MBA_UNARY, MBA_BINARY, MBA_OPAQUE, MBA_STORE, MBA_LOAD, MBA_ASSIGN,
	MBA_FLAG, MBA_WEAK, MBA_WEAK_FLAG, MBA_CMP, MBA_IF, MBA_ELSE, MBA_END,
	MBA_POP, MBA_DUP, MBA_SWAP, MBA_ROT, MBA_LONG, MBA_RELATIVE, MBA_BIND, MBA_UPDATE
} MbaEffect;

typedef struct {
	const char *token;
	union {
		ut64 reads;
		ut64 offset; // Immediate or signed displacement, modulo 2^64.
	};
	ut32 length;
	ut8 effect;
	union {
		ut8 dst; // Zero-based write destination.
		ut8 reg; // One-based source for MBA_VALUE or MBA_RELATIVE.
	};
	ut8 preserved;
} MbaStep;

typedef struct {
	MbaNode nodes[MBA_NODES];
	MbaReg regs[MBA_REGS];
	ut32 keys[MBA_REGS];
	ut64 lane_regs[64]; // initialized lazily under occupied
	const RRegSet *gprs;
	ut64 occupied;
	ut8 reg_index[1 << MBA_REG_BITS];
	MbaStep *trace;
	int nsteps, trace_cap, trace_limit;
	bool complete, partial; // A parsed path can still omit a live arm.
	ut16 literals[32];
	int nregs;
	ut16 nnodes;
	ut16 roots[MBA_PATHS], ends[MBA_PATHS];
	ut16 predicates[MBA_PATHS][MBA_BRANCH_BITS];
	ut8 false_arms[MBA_PATHS];
	const char *guards[MBA_BRANCH_BITS];
	ut8 npaths, nguards, decisions;
	int bits;
	int budget;
	ut64 mask;
	bool guarded;
	bool incomplete;
	bool low_alias;
	bool pure;
	bool zero_extend;
	bool stack_order;
	ut8 memory; // bit 0: write, bit 1: read
	bool live_opaque;
	bool opaque;
	bool *try_dfg;
	ut8 writes[MBA_NODES];
	ut64 trace_constant;
	bool trace_known;
} MbaState;

// Register cache entries and graph nodes are append-only. Only initialized
// entries are accessed; clear the index, metadata and opaque sentinel.
static inline void mba_state_init(MbaState *state, const RRegSet *gprs) {
	memset ((char *)state + offsetof (MbaState, gprs), 0, sizeof (*state) - offsetof (MbaState, gprs));
	state->nodes[0] = (MbaNode){0};
	state->gprs = gprs;
}

// Only fixed register profile names are accepted. Do not materialize virtual banks.
// When observing the low 32 bits, a wide write/read at the same offset represents
// the same word. Other overlapping writes invalidate the tracked value.
static bool mba_overlap(const RRegItem *a, const RRegItem *b) {
	return (ut64)a->offset < (ut64)b->offset + b->size
		&& (ut64)b->offset < (ut64)a->offset + a->size;
}

// Probe the live profile index with a token span. Never retain an item
// across profile replacement, arena changes or virtual bank growth.
static inline const RRegItem *mba_profile_reg(const RRegSet *gprs, RStrs token) {
	const size_t len = r_strs_len (token);
	char key[MBA_REG_NAME];
	if (!len || len >= sizeof (key)) {
		return NULL;
	}
	size_t i;
	for (i = 0; i < len; i++) {
		const ut8 c = token.a[i];
		if (!isalnum (c) && c != '_') {
			return NULL;
		}
		key[i] = c;
	}
	key[len] = 0;
	HtPP *ht = gprs->ht_regs;
	if (ht->size && ht->opt.elem_size == sizeof (HtPPKv)) {
		const HtPPBucket *bucket = &ht->table[sdb_hash (key) % ht->size];
		for (i = 0; i < bucket->count; i++) {
			const HtPPKv *kv = &bucket->arr[i];
			if (kv->key_len == len && !memcmp (token.a, kv->key, len)) {
				return kv->value;
			}
		}
	}
	// A different table layout or hash function can still resolve the name.
	return ht_pp_find (ht, key, NULL);
}

static MbaReg *mba_add_reg(MbaState *state, RStrs name, size_t len, unsigned pos, ut32 spelling) {
	int i;
	if (state->nregs == R_ARRAY_SIZE (state->regs) || !islower ((ut8)*name.a)) {
		return NULL;
	}
	const RRegItem *ri = mba_profile_reg (state->gprs, name);
	if (!ri || ri->arena != R_REG_TYPE_GPR || ri->ro || ri->is_float
			|| ri->size < 1 || ri->size > 64 || ri->offset < -2) {
		return NULL;
	}
	// Negative offsets are profile constants, never arena-backed aliases.
	if (ri->offset < 0? ri->type != R_REG_TYPE_GPR:
			(ut64)ri->offset + ri->size > (ut64)state->gprs->arena->size * 8) {
		return NULL;
	}
	// Share symbolic low words, but keep the original widths for liveness.
	const bool share = state->low_alias && state->bits == 32 && ri->type == R_REG_TYPE_GPR
		&& (ri->size == 32 || ri->size == 64) && ri->offset % 8 == 0;
	state->reg_index[pos] = state->nregs + 1;
	state->keys[state->nregs] = spelling;
	MbaReg *slot = &state->regs[state->nregs++];
	*slot = (MbaReg){ .item = ri, .word = state->nregs - 1, .length = len };
	const ut64 current = 1ULL << (state->nregs - 1);
	slot->covers = current;
	if (ri->offset < 0) {
		return slot;
	}
	// A register touches at most two 64-bit lanes. Hash collisions
	// only trigger the exact overlap check below.
	const unsigned lane = ((unsigned)ri->offset >> 6) & 63;
	const unsigned last = (((unsigned)ri->offset + ri->size - 1) >> 6) & 63;
	const ut64 first_bit = 1ULL << lane, last_bit = 1ULL << last;
	// Only registrations in the same hashed lane can overlap. The
	// occupancy bit makes each lane set lazily initialized, without
	// clearing the array for every query.
	ut64 candidates = state->occupied & first_bit? state->lane_regs[lane]: 0;
	if (last != lane) {
		const ut64 other = state->occupied & last_bit? state->lane_regs[last]: 0;
		candidates |= other;
		state->lane_regs[last] = other | current;
	}
	state->lane_regs[lane] = (state->occupied & first_bit? state->lane_regs[lane]: 0) | current;
	state->occupied |= first_bit | last_bit;
	while (candidates) {
		i = r_bits_ctz64 (candidates);
		candidates &= candidates - 1;
		MbaReg *other = &state->regs[i];
		if (other->item->offset >= 0 && mba_overlap (ri, other->item)) {
			const ut64 bit = 1ULL << i;
			other->overlaps |= current;
			slot->overlaps |= bit;
			const RRegItem *oi = other->item;
			if (share && slot->word == state->nregs - 1 && oi->type == R_REG_TYPE_GPR
					&& (oi->size == 32 || oi->size == 64) && oi->offset == ri->offset) {
				slot->word = other->word;
			}
			if (ri->offset <= oi->offset && (ut64)ri->offset + ri->size >= (ut64)oi->offset + oi->size) {
				slot->covers |= bit;
			}
			if (oi->offset <= ri->offset && (ut64)oi->offset + oi->size >= (ut64)ri->offset + ri->size) {
				other->covers |= current;
			}
		}
	}
	return slot;
}

static inline MbaReg *mba_reg(MbaState *state, RStrs name) {
	const size_t len = r_strs_len (name);
	if (!len || len >= MBA_REG_NAME) {
		return NULL;
	}
	// The first and last pair encode the full name up to four bytes.
	const ut32 key = len == 1? (ut8)*name.a:
		r_read_le16 (name.a) | ((ut32)r_read_le16 (name.b - 2) << 16);
	unsigned pos = (key * 2654435769U) >> (32 - MBA_REG_BITS);
	while (state->reg_index[pos]) {
		const unsigned id = state->reg_index[pos] - 1;
		MbaReg *r = &state->regs[id];
		if (state->keys[id] == key && len == r->length
				&& (len <= 4 || !memcmp (name.a, r->item->name, len))) {
			return r;
		}
		pos = (pos + 1) & (R_ARRAY_SIZE (state->reg_index) - 1);
	}
	return mba_add_reg (state, name, len, pos, key);
}

static bool mba_word(const MbaState *state, const RRegItem *ri) {
	return ri->type == R_REG_TYPE_GPR && ri->offset % 8 == 0
		&& (ri->size == state->bits || (state->low_alias
			&& (ri->size == 8 || ri->size == 16 || ri->size == 32 || ri->size == 64)));
}

// Zero is opaque, not a constant. Unsupported values may be discarded only if
// the requested register's dependency slice does not reach them.
static ut16 mba_node(MbaState *state, MbaNode node) {
	if (state->nnodes == R_ARRAY_SIZE (state->nodes)) {
		state->incomplete = true;
		return 0;
	}
	state->nodes[state->nnodes] = node;
	return state->nnodes++;
}

static ut16 mba_literal(MbaState *state, ut64 value) {
	ut16 *id = &state->literals[value % R_ARRAY_SIZE (state->literals)];
	if (!*id || state->nodes[*id].literal != value) {
		*id = mba_node (state, (MbaNode){ .op = 'n', .literal = value });
	}
	return *id;
}

static ut16 mba_op(MbaState *state, char op, ut16 a, ut16 b);

enum {
	MBA_TEMPORARY = 1,
	MBA_IMPLICIT = 2
};

// An implicit truncation is not an operation paid for by the input program.
static ut16 mba_narrow(MbaState *state, ut16 value, int width) {
	ut16 id = mba_op (state, '&', value, mba_literal (state, r_num_bitmask (width)));
	state->writes[id] |= MBA_IMPLICIT;
	return id;
}

static ut16 mba_read(MbaState *state, MbaReg *reg) {
	if (!reg) {
		return 0;
	}
	if (reg->value || !mba_word (state, reg->item)) {
		return reg->value;
	}
	bool modified = reg->written;
	ut64 overlapping;
	for (overlapping = reg->overlaps; overlapping; overlapping &= overlapping - 1) {
		const MbaReg *other = &state->regs[r_bits_ctz64 (overlapping)];
		if (other->written) {
			// Only a containing definition at the same little-endian offset
			// can supply the complete narrow value after a write.
			if (state->low_alias && other->value && other->item->offset == reg->item->offset
					&& other->item->size >= reg->item->size) {
				reg->value = mba_narrow (state, other->value, reg->item->size);
				return reg->value;
			}
			modified = true;
		}
	}
	if (modified) {
		return 0;
	}
	// Tie low reads to a known full-width input (e.g. eax ^ rax).
	MbaReg *input = reg;
	if (state->low_alias && reg->item->size < state->bits) {
		ut64 overlapping;
		for (overlapping = reg->overlaps; overlapping; overlapping &= overlapping - 1) {
			MbaReg *other = &state->regs[r_bits_ctz64 (overlapping)];
			const RRegItem *ri = other->item;
			if (ri->type == R_REG_TYPE_GPR && ri->offset == reg->item->offset && ri->size == state->bits) {
				input = other;
				break;
			}
		}
	}
	if (!input->initial) {
		input->initial = mba_node (state, (MbaNode){ .op = 'i', .input = input->item->name });
	}
	reg->value = input == reg? input->initial: mba_narrow (state, input->initial, reg->item->size);
	return reg->value;
}

static void mba_write(MbaState *state, MbaReg *reg, ut16 value, bool materialized) {
	ut64 overlapping;
	for (overlapping = reg->overlaps; overlapping; overlapping &= overlapping - 1) {
		state->regs[r_bits_ctz64 (overlapping)].value = 0;
	}
	reg->written = true;
	if (!mba_word (state, reg->item)) {
		value = 0;
	} else if (value && reg->item->size < state->bits) {
		value = mba_narrow (state, value, reg->item->size);
	}
	reg->value = value;
	if (materialized) {
		state->writes[value] |= MBA_TEMPORARY;
	}
}

static bool mba_eval(char op, ut64 a, ut64 b, ut64 *result) {
	switch (op) {
	case '+': *result = b + a; break;
	case '-': *result = b - a; break;
	case '*': *result = b * a; break;
	case '&': *result = b & a; break;
	case '|': *result = b | a; break;
	case '^': *result = b ^ a; break;
	case '<': *result = a < 64? b << a: 0; break;
	case '>': *result = a < 64? b >> a: 0; break;
	default: return false;
	}
	return true;
}

static ut16 mba_op(MbaState *state, char op, ut16 a, ut16 b) {
	if (!a || !b) {
		return 0;
	}
	MbaNode n = { .op = op, .a = a, .b = b };
	// Keep the edges of folded constants for the cost model.
	const MbaNode *lhs = &state->nodes[a], *rhs = &state->nodes[b];
	if ((op == '<' || op == '>') && lhs->op == 'n' && lhs->literal >= 64) {
		// ESIL saturates logical shifts; it does not mask the shift count.
		if (state->bits != 64) {
			return 0;
		}
		n.op = 'n';
	} else if (lhs->op == 'n' && rhs->op == 'n') {
		if (!mba_eval (op, lhs->literal, rhs->literal, &n.literal)) {
			return 0;
		}
		n.op = 'n';
	} else {
		const int cost = 1 + state->nodes[a].cost + state->nodes[b].cost;
		n.cost = R_MIN (cost, UT8_MAX);
	}
	return mba_node (state, n);
}

// A term is coefficient * (mask & atom[i] & atom[j] & ...), modulo 2^bits.
// Atoms are entire words. In particular a carry-producing subexpression
// becomes a single atom before a Boolean operation inspects its bits.
typedef struct {
	ut64 factors;
	ut64 mask;
	ut64 coefficient;
} MbaTerm;

typedef struct {
	ut64 constant;
	ut16 first, count;
	ut16 best;
	ut8 xor_def;
	bool columns;
} MbaForm;

typedef struct {
	MbaNode nodes[MBA_NODES];
	struct {
		ut64 factors, mask;
		ut16 id;
	} words[32];
	ut16 heads[MBA_NODES];
	ut16 atoms[64];
	ut8 index[MBA_NODES];
	ut32 word_valid;
	ut16 small_numbers[3];
	MbaTerm *terms;
	ut64 mask;
	ut16 nnodes, natoms;
	int budget;
	bool failed;
	bool lift, boundary, alternate;
} MbaAlgebra;

// Node slots are initialized at allocation; only the sentinel and
// metadata need resetting between independent algebra passes.
static inline void mba_alg_init(MbaAlgebra *alg, MbaTerm *terms, ut64 mask, int budget, bool lift) {
	memset ((char *)alg + offsetof (MbaAlgebra, heads), 0, sizeof (*alg) - offsetof (MbaAlgebra, heads));
	alg->nodes[0] = (MbaNode){ .cost = UT8_MAX };
	alg->terms = terms;
	alg->mask = mask;
	alg->nnodes = 1;
	alg->budget = budget;
	alg->lift = lift;
}

// Intern by structural equality. Hashes only select the chain to search.
static ut16 mba_intern(MbaAlgebra *alg, char op, ut16 a, ut16 b, ut64 literal) {
	const bool literal_a = alg->nodes[a].op == 'n';
	const bool literal_b = alg->nodes[b].op == 'n';
	if (op != '-' && op != '<' && op != '>' && (literal_a == literal_b? a > b: literal_a)) {
		const ut16 tmp = a;
		a = b;
		b = tmp;
	}
	const ut8 slot = op * 31 + a * 17 + b + literal + (literal >> 32);
	ut16 i;
	for (i = alg->heads[slot]; i; i = alg->nodes[i].next) {
		const MbaNode *n = &alg->nodes[i];
		if (n->op == op && n->a == a && n->b == b && n->literal == literal) {
			return i;
		}
	}
	if (alg->nnodes == MBA_NODES) {
		alg->failed = true;
		return 0;
	}
	i = alg->nnodes++;
	const int cost = a? 1 + alg->nodes[a].cost + alg->nodes[b].cost: 0;
	alg->nodes[i] = (MbaNode){ .op = op, .a = a, .b = b, .literal = literal,
		.next = alg->heads[slot], .cost = R_MIN (cost, UT8_MAX) };
	alg->heads[slot] = i;
	return i;
}

static ut16 mba_number(MbaAlgebra *alg, ut64 value) {
	value &= alg->mask;
	const unsigned slot = value < 2? value: value == alg->mask? 2: 3;
	if (slot == 3) {
		return mba_intern (alg, 'n', 0, 0, value);
	}
	ut16 id = alg->small_numbers[slot];
	if (!id) {
		id = mba_intern (alg, 'n', 0, 0, value);
		alg->small_numbers[slot] = id;
	}
	return id;
}

static ut64 mba_atom(MbaAlgebra *alg, ut16 id) {
	if (!alg->index[id]) {
		if (alg->natoms == R_ARRAY_SIZE (alg->atoms)) {
			alg->failed = true;
			return 0;
		}
		alg->atoms[alg->natoms++] = id;
		alg->index[id] = alg->natoms;
	}
	return 1ULL << (alg->index[id] - 1);
}

static void mba_accumulate(MbaAlgebra *alg, MbaForm *sum, MbaTerm t) {
	t.coefficient &= alg->mask;
	if (!t.coefficient || !t.mask || alg->failed) {
		return;
	}
	MbaTerm *terms = alg->terms + sum->first;
	int i;
	for (i = 0; i < sum->count; i++) {
		if (terms[i].factors == t.factors && terms[i].mask == t.mask) {
			terms[i].coefficient = (terms[i].coefficient + t.coefficient) & alg->mask;
			if (!terms[i].coefficient) {
				sum->count--;
				terms[i] = terms[sum->count];
			}
			return;
		}
	}
	if (sum->first + sum->count == MBA_TERMS) {
		alg->failed = true;
		return;
	}
	terms[sum->count++] = t;
}

static void mba_add_form(MbaAlgebra *alg, MbaForm *sum, const MbaForm *src, ut64 scale) {
	if (!(scale & alg->mask)) {
		return;
	}
	sum->constant = (sum->constant + scale * src->constant) & alg->mask;
	int i;
	for (i = 0; i < src->count; i++) {
		MbaTerm t = alg->terms[src->first + i];
		t.coefficient *= scale;
		mba_accumulate (alg, sum, t);
	}
}

static ut16 mba_word_term(MbaAlgebra *alg, MbaTerm term) {
	ut64 bits = term.factors;
	if (term.mask == alg->mask && bits && !(bits & (bits - 1))) {
		return alg->atoms[r_bits_ctz64 (bits)];
	}
	const unsigned slot = ((bits ^ (bits >> 32) ^ term.mask ^ (term.mask >> 32)) * 2654435769U >> 27) & 31;
	if ((alg->word_valid & (1U << slot)) && alg->words[slot].factors == bits && alg->words[slot].mask == term.mask) {
		return alg->words[slot].id;
	}
	ut16 id = 0;
	while (bits) {
		const ut16 next = alg->atoms[r_bits_ctz64 (bits)];
		id = id? mba_intern (alg, '&', id, next, 0): next;
		bits &= bits - 1;
	}
	if (term.mask != alg->mask) {
		id = mba_intern (alg, '&', id, mba_number (alg, term.mask), 0);
	}
	if (id && !alg->failed) {
		alg->words[slot].factors = term.factors;
		alg->words[slot].mask = term.mask;
		alg->words[slot].id = id;
		alg->word_valid |= 1U << slot;
	}
	return id;
}

static MbaTerm mba_column(MbaAlgebra *alg, const MbaForm *p, int i) {
	if (!p->columns) {
		return (MbaTerm){ mba_atom (alg, p->best), alg->mask, 1 };
	}
	return i < p->count? alg->terms[p->first + i]: (MbaTerm){ 0, p->constant, 1 };
}

// Describe exact scalar multiples of an arbitrary whole-word base.
// All arithmetic here is modulo the word width.
static ut16 mba_scale_base(const MbaAlgebra *alg, ut16 id, ut64 *scale) {
	*scale = 1;
	while (id) {
		const MbaNode *n = &alg->nodes[id];
		const MbaNode *a = &alg->nodes[n->a], *b = &alg->nodes[n->b];
		if (n->op == '*' && a->op == 'n') {
			*scale *= a->literal;
			id = n->b;
		} else if (n->op == '*' && b->op == 'n') {
			*scale *= b->literal;
			id = n->a;
		} else if (n->op == '-' && b->op == 'n' && !b->literal) {
			*scale = 0 - *scale;
			id = n->a;
		} else {
			break;
		}
	}
	*scale &= alg->mask;
	return id;
}

// x & -x isolates the least significant set bit. Every even multiple of
// x has that bit clear; an odd multiple preserves it. The x==0 case also
// satisfies the identity. This proof is independent of the input word.
static bool mba_lowbit_zero(const MbaAlgebra *alg, ut64 factors) {
	const unsigned count = r_bits_popcount64 (factors);
	if (count < 3 || count > 8) {
		return false;
	}
	ut16 base[8];
	ut64 scale[8];
	int i = 0;
	for (; factors; factors &= factors - 1, i++) {
		base[i] = mba_scale_base (alg, alg->atoms[r_bits_ctz64 (factors)], &scale[i]);
	}
	for (i = 0; i < count; i++) {
		if (scale[i] != 1) {
			continue;
		}
		bool negative = false, even = false;
		int j;
		for (j = 0; j < count; j++) {
			if (base[i] == base[j]) {
				negative |= scale[j] == alg->mask;
				even |= !(scale[j] & 1);
			}
		}
		if (negative && even) {
			return true;
		}
	}
	return false;
}

// Column product distributes only over forms proved bit-local. Union of
// factors is idempotent here; it is NOT idempotent in a word product.
static void mba_intersect(MbaAlgebra *alg, MbaForm *p, const MbaForm *a, const MbaForm *b, ut64 scale) {
	alg->boundary |= !a->columns || !b->columns;
	const int na = a->columns? a->count + !!a->constant: 1;
	const int nb = b->columns? b->count + !!b->constant: 1;
	alg->budget -= na * nb;
	if (alg->budget < 0) {
		alg->failed = true;
		return;
	}
	int i, j;
	for (i = 0; i < na; i++) {
		const MbaTerm x = mba_column (alg, a, i);
		for (j = 0; j < nb; j++) {
			const MbaTerm y = mba_column (alg, b, j);
			MbaTerm t = { x.factors | y.factors, x.mask & y.mask, x.coefficient * y.coefficient * scale };
			if (!t.factors) {
				p->constant = (p->constant + t.mask * scale) & alg->mask;
				continue;
			}
			// Choose one polarity per complementary mask: x&m = x - (x&~m).
			if (t.mask != alg->mask && t.mask > (alg->mask >> 1)) {
				mba_accumulate (alg, p, (MbaTerm){ t.factors, alg->mask, t.coefficient });
				t.mask ^= alg->mask;
				t.coefficient = 0 - t.coefficient;
			}
			mba_accumulate (alg, p, t);
		}
	}
}

// Ordinary multiplication is convolution over whole words, including squares.
static void mba_product(MbaAlgebra *alg, MbaForm *p, const MbaForm *a, const MbaForm *b) {
	mba_add_form (alg, p, a, b->constant);
	mba_add_form (alg, p, b, a->constant);
	p->constant = (a->constant * b->constant) & alg->mask;
	alg->budget -= a->count * b->count;
	if (alg->budget < 0) {
		alg->failed = true;
		return;
	}
	int i, j;
	ut16 words[MBA_TERMS];
	for (i = 0; i < a->count && b->count && !alg->failed; i++) {
		MbaTerm x = alg->terms[a->first + i];
		const ut16 u = mba_word_term (alg, x);
		for (j = 0; j < b->count; j++) {
			MbaTerm y = alg->terms[b->first + j];
			if (!i) {
				words[j] = mba_word_term (alg, y);
			}
			const ut16 id = mba_intern (alg, '*', u, words[j], 0);
			mba_accumulate (alg, p, (MbaTerm){ mba_atom (alg, id), alg->mask, x.coefficient * y.coefficient });
		}
	}
}

// When all nonconstant terms have the same intersection, the two endpoints
// determine every column, but only for a proved bit-local form.
static ut16 mba_boolean_mask(MbaAlgebra *alg, const MbaForm *p) {
	const MbaTerm *terms = alg->terms + p->first;
	const ut64 zero = p->constant;
	ut64 ones = zero;
	int i;
	for (i = 0; i < p->count; i++) {
		if (terms[i].factors != terms[0].factors) {
			return 0;
		}
		ones += terms[i].mask * terms[i].coefficient;
	}
	ones &= alg->mask;
	if (zero == ones) {
		return mba_number (alg, zero);
	}
	const ut16 x = mba_word_term (alg, (MbaTerm){ terms[0].factors, alg->mask, 1 });
	if (!zero) {
		return ones == alg->mask? x: mba_intern (alg, '&', x, mba_number (alg, ones), 0);
	}
	if (ones == alg->mask || (ones ^ zero) == alg->mask) {
		return mba_intern (alg, ones == alg->mask? '|': '^', x, mba_number (alg, zero), 0);
	}
	return 0;
}

// Invert the column expansion a+b-k*(a&b) for k=1 or 2.
static ut16 mba_boolean_pair(MbaAlgebra *alg, const MbaForm *p) {
	if (p->count != 3) {
		return 0;
	}
	const MbaTerm *terms = alg->terms + p->first;
	int i;
	for (i = 0; i < 3; i++) {
		const MbaTerm t = terms[i];
		const MbaTerm a = terms[(i + 1) % 3], b = terms[(i + 2) % 3];
		const ut64 k = a.coefficient;
		if (k == b.coefficient && t.factors == (a.factors | b.factors) && t.mask == (a.mask & b.mask)) {
			const ut64 neg = (0 - t.coefficient) & alg->mask;
			if (neg != k && neg != ((2 * k) & alg->mask)) {
				continue;
			}
			const ut16 x = mba_word_term (alg, a);
			ut16 id = mba_intern (alg, neg == k? '|': '^', x, mba_word_term (alg, b), 0);
			if (k != 1) {
				id = mba_intern (alg, '*', id, mba_number (alg, k), 0);
			}
			return p->constant? mba_intern (alg, '+', id, mba_number (alg, p->constant), 0): id;
		}
	}
	return 0;
}

// Compare the original operation on reduced children against the expanded
// form. Charge repeated uses in the emitted tree, not just distinct nodes.
static ut16 mba_extract(MbaAlgebra *alg, const MbaForm *p, ut16 best) {
	if (!p->count) {
		return mba_number (alg, p->constant);
	}
	const MbaTerm t = alg->terms[p->first];
	if (p->count == 1 && !p->constant && t.coefficient == 1 && t.mask == alg->mask
			&& !(t.factors & (t.factors - 1))) {
		return alg->atoms[r_bits_ctz64 (t.factors)];
	}
	if (alg->nodes[best].cost == 1 && p->columns) {
		return best;
	}
	if (p->count == 1 && p->constant > (alg->mask >> 1) && t.coefficient == p->constant) {
		const ut16 x = mba_word_term (alg, t);
		ut16 id = mba_intern (alg, '^', x, mba_number (alg, alg->mask), 0);
		if (p->constant != alg->mask) {
			id = mba_intern (alg, '*', id, mba_number (alg, 0 - p->constant), 0);
		}
		if (alg->nodes[id].cost < alg->nodes[best].cost) {
			return id;
		}
	}
	const ut16 masked = p->columns? mba_boolean_mask (alg, p): 0;
	if (masked && alg->nodes[masked].cost < alg->nodes[best].cost) {
		best = masked;
	}
	const ut16 pair = mba_boolean_pair (alg, p);
	if (pair && alg->nodes[pair].cost < alg->nodes[best].cost) {
		best = pair;
	}
	if (p->count + !!p->constant > alg->nodes[best].cost + 1) {
		return best;
	}
	// Factor a common scale without division in the modular ring.
	ut64 scale = t.coefficient;
	int i;
	if (p->constant || p->count < 2 || scale == alg->mask) {
		scale = 1;
	}
	for (i = 1; scale != 1 && i < p->count; i++) {
		if (alg->terms[p->first + i].coefficient != scale) {
			scale = 1;
		}
	}
	// Avoid materializing an expansion that cannot beat the current tree.
	if (alg->nodes[best].cost < UT8_MAX && p->count > 1) {
		int cost = p->count + !!p->constant - 1 + (scale != 1);
		bool positive = p->constant && p->constant <= (alg->mask >> 1);
		for (i = 0; i < p->count && cost <= alg->nodes[best].cost; i++) {
			const MbaTerm *term = &alg->terms[p->first + i];
			const ut64 c = scale != 1? 1: term->coefficient;
			const bool neg = c > (alg->mask >> 1);
			positive |= !neg;
			cost += (neg? (0 - c) & alg->mask: c) != 1;
			cost += term->mask != alg->mask;
			ut64 factors = term->factors;
			cost += r_bits_popcount64 (factors) - 1;
			while (factors) {
				cost += alg->nodes[alg->atoms[r_bits_ctz64 (factors)]].cost;
				factors &= factors - 1;
			}
		}
		if (cost + !positive > alg->nodes[best].cost) {
			return best;
		}
	}
	ut16 sums[2] = {0};
	for (i = 0; i < p->count + !!p->constant; i++) {
		const bool number = i == p->count;
		const MbaTerm *t = number? NULL: &alg->terms[p->first + i];
		const ut64 coefficient = scale != 1? 1: number? p->constant: t->coefficient;
		const bool negative = coefficient > (alg->mask >> 1);
		const ut64 k = negative? (0 - coefficient) & alg->mask: coefficient;
		ut16 id = number? mba_number (alg, k): mba_word_term (alg, *t);
		if (!number && k != 1) {
			id = mba_intern (alg, '*', id, mba_number (alg, k), 0);
		}
		ut16 sum = sums[negative];
		sums[negative] = sum? mba_intern (alg, '+', sum, id, 0): id;
	}
	ut16 id = sums[0]? sums[0]: mba_number (alg, 0);
	if (sums[1]) {
		id = mba_intern (alg, '-', sums[1], id, 0);
	}
	if (scale != 1) {
		id = mba_intern (alg, '*', id, mba_number (alg, scale), 0);
	}
	return alg->nodes[id].cost <= alg->nodes[best].cost? id: best;
}

typedef struct {
	RStrBuf *out;
	size_t used;
	char buf[256];
} MbaEmit;

// Batch the small tokens into one append in the common case.
static inline bool mba_emit_bytes(MbaEmit *e, const char *s, size_t n) {
	if (n > sizeof (e->buf) - e->used) {
		if (!r_strbuf_append_n (e->out, e->buf, e->used)) {
			return false;
		}
		e->used = 0;
		if (n > sizeof (e->buf)) {
			return r_strbuf_append_n (e->out, s, n);
		}
	}
	memcpy (e->buf + e->used, s, n);
	e->used += n;
	return true;
}

static bool mba_emit_node(const MbaNode *nodes, ut16 id, MbaEmit *e, int depth) {
	const MbaNode *n = &nodes[id];
	if (n->op == 'n') {
		if (n->literal == UT64_MAX) {
			return mba_emit_bytes (e, "-1", 2);
		}
		char buf[18], *end = buf + sizeof (buf), *p = end;
		ut64 v = n->literal;
		do {
			*--p = "0123456789abcdef"[v & 15];
			v >>= 4;
		} while (v);
		*--p = 'x';
		*--p = '0';
		return mba_emit_bytes (e, p, end - p);
	}
	if (n->op == 'i') {
		return mba_emit_bytes (e, n->input, strlen (n->input));
	}
	// Use the ESIL alias rather than a command redirection when replayed via ae.
	const char suffix[] = { ',', n->op, '<' };
	return depth < MBA_STACK && mba_emit_node (nodes, n->a, e, depth + 1)
		&& mba_emit_bytes (e, ",", 1) && mba_emit_node (nodes, n->b, e, depth + 1)
		&& (n->op == '>'? mba_emit_bytes (e, ",LSR", 4): mba_emit_bytes (e, suffix, n->op == '<'? 3: 2));
}

static bool mba_emit(const MbaNode *nodes, ut16 id, RStrBuf *out, const char *reg, bool extend) {
	MbaEmit e;
	e.out = out;
	e.used = 0;
	return mba_emit_node (nodes, id, &e, 0)
		&& (!extend || mba_emit_bytes (&e, ",0xffffffff,&", 13))
		&& mba_emit_bytes (&e, ",", 1)
		&& mba_emit_bytes (&e, reg, strlen (reg))
		&& mba_emit_bytes (&e, ",=", 2)
		&& r_strbuf_append_n (out, e.buf, e.used);
}

// Reuse a prior form before paying for a column product. In particular,
// long XOR chains need not expand into exponentially many intersections.
static const MbaForm *mba_reuse(const MbaState *state, const MbaForm *forms, char op, const MbaForm *a, const MbaForm *b, ut64 need) {
	if (op == '&' && (a->best == b->best || (!b->count && !(~b->constant & need)))) {
		return a;
	}
	if ((op == '|' && a->best == b->best) || ((op == '|' || op == '^') && !b->count && !(b->constant & need))) {
		return a;
	}
	if (op == '^' && a->xor_def) {
		const MbaNode *n = &state->nodes[a->xor_def];
		if (forms[n->a].best == b->best) {
			return &forms[n->b];
		}
		if (forms[n->b].best == b->best) {
			return &forms[n->a];
		}
	}
	return NULL;
}

// Exact minimum binary Boolean expression-tree plans for three columns.
// Generated by cost layers starting from 0, 1, x, y, z and closing under
// AND/OR/XOR; complement is XOR with all ones. The high byte is the cost,
// then the operation and two smaller truth tables (or literal/variable).
static const ut32 mba_truth3[256] = {
	0x006e0000, 0x035efffe, 0x0326aa03, 0x025efffc, 0x0326cc05, 0x025efffa, 0x035ef0f6, 0x035efff8,
	0x0326aa0c, 0x035efff6, 0x0226aa0f, 0x045efff4, 0x0226cc0f, 0x045efff2, 0x035ef0fe, 0x015efff0,
	0x0326f011, 0x025effee, 0x035eccde, 0x035effec, 0x035eaabe, 0x035effea, 0x045eaabc, 0x055effe8,
	0x03265a3c, 0x045effe6, 0x035ef0ea, 0x045effe4, 0x035ef0ec, 0x045effe2, 0x025ef0ee, 0x035effe0,
	0x0326aa30, 0x035effde, 0x0226aa33, 0x045effdc, 0x0326663c, 0x045effda, 0x035eccea, 0x045effd8,
	0x0226aa3c, 0x055effd6, 0x0326aa3f, 0x055effd4, 0x035ecce0, 0x035ef0dd, 0x035ef0de, 0x045effd0,
	0x025eccfc, 0x045effce, 0x035eccfe, 0x015effcc, 0x035eccf8, 0x045effca, 0x025eccfa, 0x035effc8,
	0x035ef0c8, 0x035eccf5, 0x035eccf6, 0x045effc4, 0x015eccf0, 0x045eccf1, 0x045eccf2, 0x025effc0,
	0x035eaaea, 0x035effbe, 0x0326665a, 0x045effbc, 0x025eaaee, 0x045effba, 0x035eaaec, 0x045effb8,
	0x0226cc5a, 0x055effb6, 0x035eaae0, 0x035ef0bb, 0x0326cc5f, 0x055effb2, 0x035ef0be, 0x045effb0,
	0x025eaafa, 0x045effae, 0x035eaaf8, 0x045effac, 0x035eaafe, 0x015effaa, 0x025eaafc, 0x035effa8,
	0x035ef0a8, 0x035eaaf3, 0x015eaaf0, 0x045eaaf1, 0x035eaaf6, 0x045effa2, 0x045eaaf4, 0x025effa0,
	0x0226f066, 0x055eff9e, 0x035eaac8, 0x035eccaf, 0x035ecca8, 0x035eaacf, 0x015eaacc, 0x045eaacd,
	0x045e88e0, 0x035eff96, 0x025eaac0, 0x055eff94, 0x025ecca0, 0x055eff92, 0x045eaac4, 0x037c0f66,
	0x0326f077, 0x055eff8e, 0x035eccbe, 0x045eff8c, 0x035eaade, 0x045eff8a, 0x045eaadc, 0x025eff88,
	0x025ef088, 0x055eff86, 0x045eaad0, 0x037c335a, 0x045eccb0, 0x037c553c, 0x037c665a, 0x035eff80,
	0x0226aac0, 0x045eff7e, 0x0326aac3, 0x055eff7c, 0x0326cca5, 0x055eff7a, 0x045eaa2c, 0x035eff78,
	0x0126aacc, 0x055eff76, 0x0326aacf, 0x045eff74, 0x0326ccaf, 0x045eff72, 0x045eaa24, 0x037c0f88,
	0x0326f099, 0x055eff6e, 0x045eaa38, 0x035eff6c, 0x045ecc58, 0x035eff6a, 0x025eaa3c, 0x055eff68,
	0x045eaa32, 0x025eff66, 0x035eaa30, 0x045eff64, 0x035eaa36, 0x045eff62, 0x045eaa34, 0x035eff60,
	0x0126aaf0, 0x055eff5e, 0x0326aaf3, 0x045eff5c, 0x045eaa0e, 0x025eff5a, 0x035eaa0c, 0x045eff58,
	0x0226aafc, 0x035eff56, 0x00690000, 0x037caa03, 0x035ecc60, 0x045eff52, 0x037caa0c, 0x027caa0f,
	0x0326f0bb, 0x045eff4e, 0x045eaa18, 0x037c33a0, 0x035eaa1e, 0x045eff4a, 0x045eaa1c, 0x035eff48,
	0x035ef048, 0x045eff46, 0x037caa30, 0x027caa33, 0x037c883c, 0x045eff42, 0x027caa3c, 0x037caa3f,
	0x0126ccf0, 0x055eff3e, 0x045ecc0e, 0x025eff3c, 0x0326ccf5, 0x045eff3a, 0x035eaa6c, 0x045eff38,
	0x0226ccfa, 0x035eff36, 0x035eaa60, 0x045eff34, 0x00690100, 0x037ccc05, 0x037ccc0a, 0x027ccc0f,
	0x0326f0dd, 0x045eff2e, 0x035eaa78, 0x045eff2c, 0x045eaa7e, 0x037c55c0, 0x045ecc1a, 0x035eff28,
	0x035ef028, 0x045eff26, 0x037c885a, 0x045eff24, 0x037ccc50, 0x027ccc55, 0x027ccc5a, 0x037ccc5f,
	0x0226f0ee, 0x035eff1e, 0x035eaa48, 0x045eff1c, 0x035ecc28, 0x045eff1a, 0x037c66a0, 0x045eff18,
	0x045eaa42, 0x055eff16, 0x027caac0, 0x037caac3, 0x027ccca0, 0x037ccca5, 0x017caacc, 0x037caacf,
	0x00690200, 0x037cf011, 0x037cf022, 0x027cf033, 0x037cf044, 0x027cf055, 0x027cf066, 0x037cf077,
	0x027cf088, 0x037cf099, 0x017caaf0, 0x037caaf3, 0x017cccf0, 0x037cccf5, 0x027caafc, 0x006e0100,
};

typedef struct {
	ut64 table;
	ut8 nin, cost, split, kind;
} MbaTruthMemo;

static inline ut64 mba_truth_all(unsigned n) {
	return r_num_bitmask (1U << n);
}

static unsigned mba_truth_small(ut64 table, unsigned n) {
	unsigned rows = 1U << n;
	while (rows < 8) {
		table |= table << rows;
		rows *= 2;
	}
	return table & 255;
}

static void mba_truth_split(ut64 table, unsigned n, unsigned split, ut64 *lo, ut64 *hi) {
	static const ut32 masks[] = { 0x55555555U, 0x33333333U, 0x0f0f0f0fU, 0x00ff00ffU, 0x0000ffffU };
	ut32 a = table & masks[split], b = (table >> (1U << split)) & masks[split];
	unsigned i;
	// Pack the separated bit groups without walking every truth row.
	for (i = split; i + 1 < n; i++) {
		const unsigned shift = 1U << i;
		a = (a | (a >> shift)) & masks[i + 1];
		b = (b | (b >> shift)) & masks[i + 1];
	}
	*lo = a;
	*hi = b;
}

enum {
	MBA_TR_SAME, MBA_TR_VAR, MBA_TR_NOT, MBA_TR_AND, MBA_TR_OR,
	MBA_TR_NANDSIDE, MBA_TR_NORSIDE, MBA_TR_XOR, MBA_TR_MUX, MBA_TR_UP, MBA_TR_DOWN
};

static unsigned mba_truth_cost(ut64 table, unsigned n, MbaTruthMemo *cache, MbaTruthMemo *result) {
	if (n <= 3) {
		return mba_truth3[mba_truth_small (table, n)] >> 24;
	}
	if (!table || table == mba_truth_all (n)) {
		return 0;
	}
	const unsigned slot = (table ^ (table >> 8) ^ (table >> 16) ^ (table >> 24) ^ (n * 2654435769U)) & 255;
	MbaTruthMemo *entry = &cache[slot];
	if (entry->nin == n && entry->table == table) {
		if (result) {
			*result = *entry;
		}
		return entry->cost;
	}
	MbaTruthMemo best = { .table = table, .nin = n, .cost = UT8_MAX };
	const ut64 all = mba_truth_all (n - 1);
	unsigned v;
	for (v = 0; v < n; v++) {
		ut64 lo, hi;
		mba_truth_split (table, n, v, &lo, &hi);
		unsigned kind, cost;
		if (lo == hi) {
			kind = MBA_TR_SAME;
			cost = mba_truth_cost (lo, n - 1, cache, NULL);
		} else if (!lo && hi == all) {
			kind = MBA_TR_VAR;
			cost = 0;
		} else if (lo == all && !hi) {
			kind = MBA_TR_NOT;
			cost = 1;
		} else if (!lo || hi == all) {
			kind = !lo? MBA_TR_AND: MBA_TR_OR;
			cost = 1 + mba_truth_cost (!lo? hi: lo, n - 1, cache, NULL);
		} else if (!hi || lo == all) {
			kind = !hi? MBA_TR_NANDSIDE: MBA_TR_NORSIDE;
			cost = 2 + mba_truth_cost (!hi? lo: hi, n - 1, cache, NULL);
		} else if ((lo ^ hi) == all) {
			kind = MBA_TR_XOR;
			cost = 1 + mba_truth_cost (lo, n - 1, cache, NULL);
		} else {
			kind = MBA_TR_MUX;
			const unsigned a = mba_truth_cost (lo, n - 1, cache, NULL);
			const unsigned b = mba_truth_cost (hi, n - 1, cache, NULL);
			cost = a + b + 4;
			if ((lo & hi) == lo) {
				const unsigned c = a + 2 + mba_truth_cost (lo ^ hi, n - 1, cache, NULL);
				if (c < cost) {
					kind = MBA_TR_UP;
					cost = c;
				}
			} else if ((lo & hi) == hi) {
				const unsigned c = b + 3 + mba_truth_cost (lo ^ hi, n - 1, cache, NULL);
				if (c < cost) {
					kind = MBA_TR_DOWN;
					cost = c;
				}
			}
		}
		if (cost < best.cost) {
			best.cost = cost;
			best.split = v;
			best.kind = kind;
		}
		if (!cost) {
			break;
		}
	}
	*entry = best;
	if (result) {
		*result = best;
	}
	return best.cost;
}

static ut16 mba_truth_emit3(MbaAlgebra *alg, unsigned t, const ut16 *atoms, unsigned n) {
	const ut32 plan = mba_truth3[t];
	const char op = (plan >> 16) & 255;
	const unsigned a = (plan >> 8) & 255, b = plan & 255;
	if (op == 'n') {
		return mba_number (alg, a? alg->mask: 0);
	}
	if (op == 'i') {
		return a < n? atoms[a]: mba_number (alg, 0);
	}
	const ut16 x = mba_truth_emit3 (alg, a, atoms, n);
	const ut16 y = mba_truth_emit3 (alg, b, atoms, n);
	return mba_intern (alg, op, x, y, 0);
}

static ut16 mba_truth_emit(MbaAlgebra *alg, ut64 table, const ut16 *atoms, unsigned n, MbaTruthMemo *cache) {
	if (n <= 3) {
		return mba_truth_emit3 (alg, mba_truth_small (table, n), atoms, n);
	}
	if (!table || table == mba_truth_all (n)) {
		return mba_number (alg, table? alg->mask: 0);
	}
	MbaTruthMemo plan;
	mba_truth_cost (table, n, cache, &plan);
	ut16 child[MBA_PACKED_INPUTS];
	unsigned i, j = 0;
	for (i = 0; i < n; i++) {
		if (i != plan.split) {
			child[j++] = atoms[i];
		}
	}
	ut64 lo, hi;
	mba_truth_split (table, n, plan.split, &lo, &hi);
	const ut16 x = atoms[plan.split];
	switch (plan.kind) {
	case MBA_TR_SAME: return mba_truth_emit (alg, lo, child, n - 1, cache);
	case MBA_TR_VAR: return x;
	case MBA_TR_NOT: return mba_intern (alg, '^', x, mba_number (alg, alg->mask), 0);
	case MBA_TR_AND: case MBA_TR_OR: case MBA_TR_XOR: {
		const char op = plan.kind == MBA_TR_AND? '&': plan.kind == MBA_TR_OR? '|': '^';
		return mba_intern (alg, op, x, mba_truth_emit (alg, op == '&'? hi: lo, child, n - 1, cache), 0);
	}
	case MBA_TR_NANDSIDE: case MBA_TR_NORSIDE: {
		const ut16 nx = mba_intern (alg, '^', x, mba_number (alg, alg->mask), 0);
		return mba_intern (alg, plan.kind == MBA_TR_NANDSIDE? '&': '|', nx,
			mba_truth_emit (alg, plan.kind == MBA_TR_NANDSIDE? lo: hi, child, n - 1, cache), 0);
	}
	case MBA_TR_UP: case MBA_TR_DOWN: {
		const bool down = plan.kind == MBA_TR_DOWN;
		const ut16 selector = down? mba_intern (alg, '^', x, mba_number (alg, alg->mask), 0): x;
		const ut16 diff = mba_truth_emit (alg, lo ^ hi, child, n - 1, cache);
		const ut16 common = mba_truth_emit (alg, down? hi: lo, child, n - 1, cache);
		return mba_intern (alg, '|', common, mba_intern (alg, '&', selector, diff, 0), 0);
	}
	default: {
		const ut16 a = mba_intern (alg, '&', x, mba_truth_emit (alg, hi, child, n - 1, cache), 0);
		const ut16 nx = mba_intern (alg, '^', x, mba_number (alg, alg->mask), 0);
		const ut16 b = mba_intern (alg, '&', nx, mba_truth_emit (alg, lo, child, n - 1, cache), 0);
		return mba_intern (alg, '|', a, b, 0);
	}
	}
}

#define MBA_SIGNATURE_LEVELS 8
typedef struct {
	ut64 wordmask, all, constant, table[MBA_SIGNATURE_LEVELS], coef[MBA_SIGNATURE_LEVELS];
	unsigned n, count, cost, attempts;
	MbaTruthMemo cache[256];
} MbaSignaturePlan;

// Offer an exact decomposition into scaled Boolean functions. Complement
// choices trade one constant offset against a cheaper Boolean function.
static void mba_signature_offer(MbaSignaturePlan *plan, ut64 base, const ut64 *tables, const ut64 *coefs, unsigned k) {
	if (plan->attempts++ >= 128 || plan->cost <= 1) {
		return;
	}
	ut64 t[MBA_SIGNATURE_LEVELS], c[MBA_SIGNATURE_LEVELS];
	unsigned n = 0, i;
	for (i = 0; i < k; i++) {
		if (!tables[i] || !coefs[i]) {
			continue;
		}
		if (tables[i] == plan->all) {
			base -= coefs[i];
			continue;
		}
		t[n] = tables[i];
		c[n++] = coefs[i];
	}
	if (n && n - 1 >= plan->cost) {
		return;
	}
	int delta[MBA_SIGNATURE_LEVELS], sign_delta[MBA_SIGNATURE_LEVELS];
	int cost = 0, positive = 0;
	for (i = 0; i < n; i++) {
		const int a = mba_truth_cost (t[i], plan->n, plan->cache, NULL);
		const int b = mba_truth_cost (t[i] ^ plan->all, plan->n, plan->cache, NULL);
		cost += a + (c[i] != 1 && c[i] != plan->wordmask);
		positive += c[i] != plan->wordmask;
		delta[i] = b - a;
		sign_delta[i] = (c[i] != 1) - (c[i] != plan->wordmask);
	}
	ut64 constant = base & plan->wordmask, chosen_constant = 0;
	unsigned polarity = 0, chosen = 0, best = plan->cost, step;
	for (step = 0; step < (1U << n); step++) {
		if (step) {
			const unsigned k = r_bits_ctz32 (step);
			polarity ^= 1U << k;
			const bool flip = polarity & (1U << k);
			constant = (constant + (flip? 0 - c[k]: c[k])) & plan->wordmask;
			cost += flip? delta[k]: -delta[k];
			positive += flip? sign_delta[k]: -sign_delta[k];
		}
		const unsigned items = n + !!constant;
		const unsigned score = cost + (items? items - 1 + !(positive || constant): 0);
		if (score < best || (score == best && score < plan->cost && polarity < chosen)) {
			best = score;
			chosen = polarity;
			chosen_constant = constant;
		}
	}
	if (best < plan->cost) {
		plan->cost = best;
		plan->count = n;
		plan->constant = chosen_constant;
		for (i = 0; i < n; i++) {
			const bool flip = chosen & (1U << i);
			plan->table[i] = flip? t[i] ^ plan->all: t[i];
			plan->coef[i] = flip? (0 - c[i]) & plan->wordmask: c[i];
		}
	}
}

static void mba_signature_subset(MbaSignaturePlan *plan, const ut64 *values,
		const ut64 *classes, unsigned count, ut64 base, const ut64 *weights, unsigned n) {
	ut64 tables[3] = {0}, sums[8] = {0};
	unsigned i;
	for (i = 1; i < (1U << n); i++) {
		sums[i] = (sums[i & (i - 1)] + weights[r_bits_ctz32 (i)]) & plan->wordmask;
	}
	unsigned r;
	for (r = 0; r < count; r++) {
		const ut64 value = (base - values[r]) & plan->wordmask;
		unsigned pick;
		for (pick = 0; pick < (1U << n) && sums[pick] != value; pick++) {}
		if (pick == (1U << n)) {
			return;
		}
		while (pick) {
			tables[r_bits_ctz32 (pick)] |= classes[r];
			pick &= pick - 1;
		}
	}
	mba_signature_offer (plan, base, tables, weights, n);
}

// Uniform signatures are complete, not samples. Decompose the distinct
// values into Boolean classes, or a small additive basis of two/three
// shared weights. Each row is checked exactly modulo the machine word.
static MBA_NOINLINE ut16 mba_signature_build(const MbaAlgebra *alg, const MbaForm *p, unsigned limit, MbaAlgebra *trial) {
	if (alg->failed || limit < 3 || p->count < 2) {
		return 0;
	}
	ut64 support = 0;
	int i;
	for (i = 0; i < p->count; i++) {
		const MbaTerm *t = &alg->terms[p->first + i];
		if (t->mask != alg->mask) {
			return 0;
		}
		support |= t->factors;
	}
	const unsigned n = r_bits_popcount64 (support);
	if (n < 2 || n > 5) {
		return 0;
	}
	ut16 atoms[MBA_PACKED_INPUTS];
	ut8 slots[64];
	ut64 active = support;
	for (i = 0; active; i++, active &= active - 1) {
		const unsigned slot = r_bits_ctz64 (active);
		atoms[i] = alg->atoms[slot];
		slots[slot] = i;
		if (alg->nodes[atoms[i]].op != 'i') {
			return 0;
		}
	}
	const unsigned rows = 1U << n;
	ut64 values[1 << MBA_PACKED_INPUTS] = { p->constant };
	for (i = 0; i < p->count; i++) {
		const MbaTerm *t = &alg->terms[p->first + i];
		ut64 factors = t->factors;
		unsigned row = 0;
		while (factors) {
			row |= 1U << slots[r_bits_ctz64 (factors)];
			factors &= factors - 1;
		}
		values[row] -= t->coefficient;
	}
	// A subset zeta transform evaluates the complete signature once.
	for (i = 1; i < rows; i *= 2) {
		unsigned r;
		for (r = 0; r < rows; r++) {
			if (r & i) {
				values[r] += values[r ^ i];
			}
		}
	}
	ut64 unique[MBA_SIGNATURE_LEVELS], classes[MBA_SIGNATURE_LEVELS] = {0};
	unsigned count = 0, r;
	for (r = 0; r < rows; r++) {
		const ut64 value = values[r] & alg->mask;
		unsigned j;
		for (j = 0; j < count && unique[j] != value; j++) {}
		if (j == count) {
			if (count == MBA_SIGNATURE_LEVELS) {
				return 0;
			}
			unique[count++] = value;
		}
		classes[j] |= 1ULL << r;
	}
	MbaSignaturePlan plan = { .wordmask = alg->mask, .all = mba_truth_all (n), .n = n, .cost = limit };
	unsigned base;
	for (base = 0; base < count && plan.cost > 1; base++) {
		ut64 coef[MBA_SIGNATURE_LEVELS], table[MBA_SIGNATURE_LEVELS];
		unsigned k = 0, j;
		const ut64 c = unique[base];
		for (j = 0; j < count; j++) {
			if (j != base) {
				coef[k] = (c - unique[j]) & alg->mask;
				table[k++] = classes[j];
			}
		}
		mba_signature_offer (&plan, c, table, coef, k);
		if (plan.attempts >= 128) {
			break;
		}
		// Derive the third weight from the first uncovered value.
		unsigned a, b;
		for (a = 0; a < k && plan.cost > 2 && plan.attempts < 128; a++) {
			for (b = a; b < k && plan.cost > 2 && plan.attempts < 128; b++) {
				ut64 w[3] = {coef[a], coef[b], 0};
				const ut64 sum = (w[0] + w[1]) & alg->mask;
				unsigned j;
				for (j = 0; j < k; j++) {
					if (coef[j] != w[0] && coef[j] != w[1] && coef[j] != sum) {
						break;
					}
				}
				if (j == k) {
					mba_signature_subset (&plan, unique, classes, count, c, w, 2);
				} else if (plan.cost > 4) {
					const ut64 partial[] = {0, w[0], w[1], sum};
					unsigned q;
					for (q = 0; q < R_ARRAY_SIZE (partial) && plan.attempts < 128; q++) {
						w[2] = (coef[j] - partial[q]) & alg->mask;
						if (w[2]) {
							mba_signature_subset (&plan, unique, classes, count, c, w, 3);
						}
					}
				}
			}
		}
	}
	if (plan.cost >= limit) {
		return 0;
	}
	MbaTerm terms[MBA_TERMS];
	mba_alg_init (trial, terms, alg->mask, alg->budget, false);
	for (i = 0; i < n; i++) {
		trial->nodes[trial->nnodes] = alg->nodes[atoms[i]];
		atoms[i] = trial->nnodes++;
	}
	ut16 sum[2] = {0};
	for (i = 0; i < plan.count; i++) {
		ut16 id = mba_truth_emit (trial, plan.table[i], atoms, n, plan.cache);
		const ut64 c = plan.coef[i];
		const bool neg = c == alg->mask;
		if (c != 1 && !neg) {
			id = mba_intern (trial, '*', id, mba_number (trial, c), 0);
		}
		sum[neg] = sum[neg]? mba_intern (trial, '+', sum[neg], id, 0): id;
	}
	if (plan.constant) {
		const ut16 id = mba_number (trial, plan.constant);
		sum[0] = sum[0]? mba_intern (trial, '+', sum[0], id, 0): id;
	}
	ut16 id = sum[0]? sum[0]: mba_number (trial, 0);
	if (sum[1]) {
		id = mba_intern (trial, '-', sum[1], id, 0);
	}
	if (id && !trial->failed && trial->nodes[id].cost < limit) {
		return id;
	}
	return 0;
}

static ut16 mba_signature_extract(MbaAlgebra *alg, const MbaForm *p, ut16 best) {
	MbaAlgebra trial;
	const ut16 id = mba_signature_build (alg, p, alg->nodes[best].cost, &trial);
	if (id) {
		memcpy (alg->nodes, trial.nodes, (id + 1) * sizeof (MbaNode));
		alg->nnodes = id + 1;
		return id;
	}
	return best;
}

// Additively independent support components need not share a truth table.
static ut16 mba_signature_import(MbaAlgebra *dst, const MbaAlgebra *src, ut16 id, ut16 *map) {
	if (!id || dst->failed) {
		return 0;
	}
	if (map[id]) {
		return map[id];
	}
	const MbaNode *n = &src->nodes[id];
	if (n->op == 'i') {
		ut16 i;
		for (i = 1; i < dst->nnodes; i++) {
			if (dst->nodes[i].op == 'i' && dst->nodes[i].input == n->input) {
				return map[id] = i;
			}
		}
		if (dst->nnodes == MBA_NODES) {
			dst->failed = true;
			return 0;
		}
		dst->nodes[dst->nnodes] = (MbaNode){ .op = 'i', .input = n->input };
		return map[id] = dst->nnodes++;
	}
	if (n->op == 'n') {
		return map[id] = mba_number (dst, n->literal);
	}
	const ut16 a = mba_signature_import (dst, src, n->a, map);
	const ut16 b = mba_signature_import (dst, src, n->b, map);
	return map[id] = a && b? mba_intern (dst, n->op, a, b, 0): 0;
}

static MBA_NOINLINE ut16 mba_signature_partition(const MbaAlgebra *alg, const MbaForm *p, ut16 best, MbaAlgebra *trial) {
	if (alg->failed || !best || alg->nodes[best].cost < 5 || p->count < 3) {
		return 0;
	}
	ut64 groups[MBA_PACKED_INPUTS] = {0}, support = 0;
	unsigned count = 0, i;
	for (i = 0; i < p->count; i++) {
		const MbaTerm *t = &alg->terms[p->first + i];
		if (t->mask != alg->mask) {
			return 0;
		}
		ut64 g = t->factors;
		support |= g;
		unsigned j;
		for (j = 0; j < count;) {
			if (g & groups[j]) {
				g |= groups[j];
				groups[j] = groups[--count];
			} else {
				j++;
			}
		}
		if (count == MBA_PACKED_INPUTS) {
			return 0;
		}
		groups[count++] = g;
	}
	if (count < 2 || r_bits_popcount64 (support) > MBA_PACKED_INPUTS) {
		return 0;
	}
	// Opaque arithmetic words remain exact symbolic atoms. Their
	// underlying inputs may overlap another component; additivity
	// holds for arbitrary values of all materialized words.
	MbaTerm scratch[MBA_TERMS];
	mba_alg_init (trial, scratch, alg->mask, alg->budget, false);
	unsigned constant_group = 0, largest = 0, g;
	for (g = 0; g < count; g++) {
		unsigned terms = 0, j;
		for (j = 0; j < p->count; j++) {
			terms += !!(alg->terms[p->first + j].factors & groups[g]);
		}
		if (terms > largest) {
			largest = terms;
			constant_group = g;
		}
	}
	ut16 sums[2] = {0};
	for (i = 0; i < count; i++) {
		MbaAlgebra part;
		MbaTerm terms[MBA_TERMS];
		mba_alg_init (&part, terms, alg->mask, alg->budget, false);
		// Rebuild the exact atom graphs, preserving the factor slots.
		ut16 map[MBA_NODES] = {0};
		ut64 active = groups[i];
		while (active) {
			const unsigned k = r_bits_ctz64 (active);
			const ut16 id = mba_signature_import (&part, alg, alg->atoms[k], map);
			if (!id || part.failed) {
				return 0;
			}
			part.atoms[k] = id;
			part.natoms = R_MAX (part.natoms, k + 1);
			active &= active - 1;
		}
		MbaForm f = { .constant = i == constant_group? p->constant: 0 };
		unsigned j;
		for (j = 0; j < p->count; j++) {
			const MbaTerm t = alg->terms[p->first + j];
			if (t.factors & groups[i]) {
				mba_accumulate (&part, &f, t);
			}
		}
		ut16 next = mba_extract (&part, &f, 0);
		if (!next || part.failed) {
			return 0;
		}
		next = mba_signature_extract (&part, &f, next);
		const MbaNode *node = &part.nodes[next];
		const bool sub = node->op == '-' && part.nodes[node->b].op == 'n' && !part.nodes[node->b].literal;
		const bool mul = node->op == '*' && part.nodes[node->b].op == 'n' && part.nodes[node->b].literal == alg->mask;
		const bool neg = sub || mul;
		memset (map, 0, sizeof (map));
		const ut16 id = mba_signature_import (trial, &part, neg? node->a: next, map);
		if (!id || trial->failed) {
			return 0;
		}
		sums[neg] = sums[neg]? mba_intern (trial, '+', sums[neg], id, 0): id;
	}
	ut16 id = sums[0]? sums[0]: mba_number (trial, 0);
	if (sums[1]) {
		id = mba_intern (trial, '-', sums[1], id, 0);
	}
	if (id && !trial->failed && trial->nodes[id].cost < alg->nodes[best].cost) {
		return id;
	}
	return 0;
}

// Only complete columns are eligible. Restrict the speculative sparse
// pass before copying or allocating any candidate graph.
static bool mba_signature_eligible(const MbaAlgebra *alg, const MbaForm *p, bool sparse) {
	ut64 support = 0;
	unsigned i;
	for (i = 0; i < p->count; i++) {
		const MbaTerm *t = &alg->terms[p->first + i];
		if (t->mask != alg->mask) {
			return false;
		}
		support |= t->factors;
	}
	if (r_bits_popcount64 (support) > MBA_PACKED_INPUTS) {
		return false;
	}
	if (!sparse) {
		return true;
	}
	ut64 leaves = 0;
	while (support) {
		const unsigned k = r_bits_ctz64 (support);
		if (alg->nodes[alg->atoms[k]].op == 'i') {
			leaves |= 1ULL << k;
		}
		support &= support - 1;
	}
	unsigned terms = 0;
	for (i = 0; i < p->count; i++) {
		terms += !(alg->terms[p->first + i].factors & ~leaves);
	}
	return terms >= 2 && r_bits_popcount64 (leaves) >= 2;
}

static MBA_NOINLINE ut16 mba_uniform_candidate(const MbaAlgebra *alg, const MbaForm *p, ut16 best, MbaAlgebra *out) {
	if (alg->failed || !best || alg->nodes[best].cost < 3 || p->count < 2
			|| !mba_signature_eligible (alg, p, false)) {
		return 0;
	}
	const ut16 partition = mba_signature_partition (alg, p, best, out);
	if (!partition) {
		return mba_signature_build (alg, p, alg->nodes[best].cost, out);
	}
	// A cheaper partition is an upper bound on the full search; allow
	// a tied complete signature so earlier deterministic choices survive.
	MbaAlgebra other;
	const unsigned limit = R_MIN (alg->nodes[best].cost, out->nodes[partition].cost + 1);
	const ut16 id = mba_signature_build (alg, p, limit, &other);
	if (id && other.nodes[id].cost <= out->nodes[partition].cost) {
		memcpy (out->nodes, other.nodes, (id + 1) * sizeof (MbaNode));
		out->nnodes = id + 1;
		out->failed = false;
		return id;
	}
	return partition;
}

static ut16 mba_uniform_extract(MbaAlgebra *alg, const MbaForm *p, ut16 best) {
	MbaAlgebra trial;
	const ut16 id = mba_uniform_candidate (alg, p, best, &trial);
	if (id) {
		memcpy (alg->nodes, trial.nodes, (id + 1) * sizeof (MbaNode));
		alg->nnodes = id + 1;
		return id;
	}
	return best;
}

typedef struct {
	MbaNode *nodes;
	ut16 root;
} MbaSignatureResult;

static ut16 mba_finish_root(MbaAlgebra *alg, ut16 id);

// Do not reserve a second full algebra in the common solve frame. Only
// a strictly smaller speculative result pays for a compact graph copy.
static MBA_NOINLINE void mba_sparse_signature(const MbaAlgebra *alg, const MbaForm *p,
		ut16 best, MbaSignatureResult *result) {
	MbaAlgebra trial;
	ut16 id = mba_uniform_candidate (alg, p, best, &trial);
	if (!id) {
		return;
	}
	id = mba_finish_root (&trial, id);
	const size_t size = (id + 1) * sizeof (MbaNode);
	MbaNode *nodes = malloc (size);
	if (nodes) {
		memcpy (nodes, trial.nodes, size);
		result->nodes = nodes;
		result->root = id;
	}
}

// For large uniform linear cones, transpose the evaluation. Propagate
// arithmetic weights backwards once, then evaluate all Boolean columns
// in parallel. A bit set in the truth table denotes the word -1.
static ut16 mba_packed(MbaAlgebra *alg, const MbaState *state, const bool *live, ut16 root, int inputs) {
	ut64 weight[MBA_NODES] = {0};
	bool column[MBA_NODES] = {0};
	weight[root] = 1;
	int i, j;
	for (i = root; i > 0; i--) {
		if (!live[i]) {
			continue;
		}
		const MbaNode *n = &state->nodes[i];
		if (n->op == 'i') {
			continue;
		}
		if (n->op == 'n') {
			const ut64 value = n->literal & alg->mask;
			if (column[i] && value && value != alg->mask) {
				return 0;
			}
			continue;
		}
		if (n->op == '&' || n->op == '|' || n->op == '^') {
			column[n->a] = column[n->b] = true;
			continue;
		}
		if (column[i]) {
			return 0;
		}
		const MbaNode *a = &state->nodes[n->a], *b = &state->nodes[n->b];
		if (n->op == '+' || n->op == '-') {
			weight[n->a] += n->op == '+'? weight[i]: 0 - weight[i];
			weight[n->b] += weight[i];
		} else if (n->op == '*' && a->op == 'n') {
			weight[n->b] += weight[i] * a->literal;
		} else if (n->op == '*' && b->op == 'n') {
			weight[n->a] += weight[i] * b->literal;
		} else if (n->op == '<' && a->op == 'n' && !a->a && a->literal < 64) {
			weight[n->b] += weight[i] << a->literal;
		} else {
			return 0;
		}
	}
	ut64 truth[MBA_NODES], coeff[1 << MBA_PACKED_INPUTS] = {0};
	const int rows = 1 << inputs;
	MbaForm p = {0};
	for (i = 1; i <= root; i++) {
		if (!live[i]) {
			continue;
		}
		const MbaNode *n = &state->nodes[i];
		ut64 bits = 0;
		switch (n->op) {
		case 'i': {
			const int stride = 1 << alg->natoms;
			for (j = stride; j < rows; j += 2 * stride) {
				bits |= ((1ULL << stride) - 1) << j;
			}
			alg->atoms[alg->natoms++] = alg->nnodes;
			alg->nodes[alg->nnodes++] = *n;
			break;
		}
		case 'n':
			p.constant += weight[i] * n->literal;
			truth[i] = (n->literal & alg->mask)? UT64_MAX: 0;
			continue;
		case '&': bits = truth[n->a] & truth[n->b]; break;
		case '|': bits = truth[n->a] | truth[n->b]; break;
		case '^': bits = truth[n->a] ^ truth[n->b]; break;
		default: continue;
		}
		truth[i] = bits;
		if (weight[i]) {
			for (j = 0; j < rows; j++) {
				if (bits & (1ULL << j)) {
					coeff[j] -= weight[i];
				}
			}
		}
	}
	// Subset Möbius inversion yields the same AND basis as sparse products.
	for (i = 1; i < rows; i *= 2) {
		for (j = 0; j < rows; j++) {
			if (j & i) {
				coeff[j] -= coeff[j ^ i];
			}
		}
	}
	p.constant = (p.constant + coeff[0]) & alg->mask;
	for (i = 1; i < rows; i++) {
		mba_accumulate (alg, &p, (MbaTerm){ i, alg->mask, 0 - coeff[i] });
	}
	const ut16 best = mba_extract (alg, &p, 0);
	return best && state->pure? mba_uniform_extract (alg, &p, best): best;
}

// A consumer may observe just a few bits. At joins take the union, not
// the intersection: DUP and temporaries can feed differently masked uses.
static void mba_demand(const MbaState *state, ut64 *need, ut16 root) {
	need[root] = state->mask;
	int i;
	for (i = root; i > 0; i--) {
		const MbaNode *n = &state->nodes[i];
		const ut64 bits = need[i];
		if (!bits || !n->a || n->op == 'n') {
			continue;
		}
		const MbaNode *a = &state->nodes[n->a], *b = &state->nodes[n->b];
		ut64 x = bits, y = bits;
		switch (n->op) {
		case '&':
		case '|':
			if (a->op == 'n') {
				y &= n->op == '&'? a->literal: ~a->literal;
			}
			if (b->op == 'n') {
				x &= n->op == '&'? b->literal: ~b->literal;
			}
			break;
		case '+':
		case '-':
		case '*':
			// Carries and borrows depend on the entire lower prefix.
			x = y = UT64_MAX >> r_bits_clz64 (bits);
			if (n->op == '*') {
				if (a->op == 'n' && a->literal) {
					y >>= r_bits_ctz64 (a->literal);
				}
				if (b->op == 'n' && b->literal) {
					x >>= r_bits_ctz64 (b->literal);
				}
			}
			break;
		case '<':
		case '>':
			x = y = state->mask;
			if (a->op == 'n' && a->literal < 64) {
				y = n->op == '<'? bits >> a->literal: bits << a->literal;
			}
			break;
		}
		need[n->a] |= x;
		need[n->b] |= y;
	}
}

// Collect individual input bits, not words. No statistical acceptance.
static int mba_support(const MbaState *state, const ut64 *need, ut16 root, ut8 *input, ut64 *toggle) {
	int i, n = 0;
	for (i = 1; i <= root; i++) {
		if (state->nodes[i].op != 'i') {
			continue;
		}
		ut64 bits = need[i];
		while (bits) {
			if (n == MBA_PACKED_INPUTS) {
				return -1;
			}
			input[n] = i;
			toggle[n++] = bits & (0 - bits);
			bits &= bits - 1;
		}
	}
	return n;
}

static bool mba_eval_needed(const MbaState *state, const ut64 *need, ut16 root, ut64 *values) {
	int i;
	for (i = 1; i <= root; i++) {
		if (!need[i]) {
			continue;
		}
		const MbaNode *op = &state->nodes[i];
		if (op->op == 'n') {
			values[i] = op->literal;
		} else if (op->op != 'i' && !mba_eval (op->op, values[op->a], values[op->b], &values[i])) {
			return false;
		}
	}
	return true;
}

// Small cones can depend on just a handful of individual input bits,
// including carry-dependent bits. Enumerate their complete Cartesian product.
typedef enum { MBA_RESIDUE_UNKNOWN, MBA_RESIDUE_CONSTANT, MBA_RESIDUE_VARIABLE } MbaResidue;
static MbaResidue mba_residue(const MbaState *state, const ut64 *need, ut16 root, int *budget, ut64 *value) {
	ut8 input[MBA_PACKED_INPUTS];
	ut64 toggle[MBA_PACKED_INPUTS];
	const int n = mba_support (state, need, root, input, toggle);
	if (n < 0) {
		return MBA_RESIDUE_UNKNOWN;
	}
	const int rows = 1 << n;
	if (root * rows > *budget) {
		return MBA_RESIDUE_UNKNOWN;
	}
	*budget -= root * rows;
	ut64 values[MBA_NODES] = {0};
	ut64 constant = 0;
	int row;
	for (row = 0; row < rows; row++) {
		if (row) {
			// Consecutive Gray codes differ at the least significant set bit of row.
			const int flip = r_bits_ctz32 (row);
			values[input[flip]] ^= toggle[flip];
		}
		if (!mba_eval_needed (state, need, root, values)) {
			return MBA_RESIDUE_UNKNOWN;
		}
		const ut64 result = values[root] & state->mask;
		if (row && result != constant) {
			return MBA_RESIDUE_VARIABLE;
		}
		constant = result;
	}
	*value = constant;
	return MBA_RESIDUE_CONSTANT;
}

// A result need not hold outside its own path. For a small complete bit
// support, test assignments satisfying each path's guards. Opaque guards
// impose no restriction, so this remains a conservative proof.
static bool mba_guarded_choice(const MbaState *state, int ops, ut64 *value, ut16 *id) {
	if (state->npaths < 2 || state->bits != 64 || state->memory) {
		return false;
	}
	ut64 need[MBA_NODES] = {0};
	const ut16 end = state->ends[state->npaths - 1] - 1;
	int p, g;
	ut16 top = 0;
	for (p = 0; p < state->npaths; p++) {
		const ut16 root = state->roots[p];
		need[root] = state->mask;
		top = R_MAX (top, root);
		for (g = 0; g < state->nguards; g++) {
			const ut16 test = state->predicates[p][g];
			if (test) {
				need[test] = state->mask;
				top = R_MAX (top, test);
			}
		}
	}
	// Backward transfers distribute over the union of demanded bits.
	// Seed every observation before traversing their common DAG once.
	mba_demand (state, need, top);
	ut8 input[MBA_PACKED_INPUTS];
	ut64 toggle[MBA_PACKED_INPUTS];
	const int n = mba_support (state, need, end, input, toggle);
	if (n < 0 || (end + state->npaths * state->nguards) * (1 << n) > MBA_PRODUCTS) {
		return false;
	}
	ut64 values[MBA_NODES] = {0};
	bool constant = true;
	unsigned candidates = (1U << state->npaths) - 1;
	int row;
	for (row = 0; row < (1 << n); row++) {
		if (row) {
			const int flip = r_bits_ctz32 (row);
			values[input[flip]] ^= toggle[flip];
		}
		if (!mba_eval_needed (state, need, end, values)) {
			return false;
		}
		bool covered = false;
		ut64 expected = 0;
		for (p = 0; p < state->npaths; p++) {
			for (g = 0; g < state->nguards; g++) {
				const ut16 test = state->predicates[p][g];
				if (test && ((!values[test]) != !!(state->false_arms[p] & (1U << g)))) {
					break;
				}
			}
			if (g != state->nguards) {
				continue;
			}
			const ut64 result = values[state->roots[p]];
			if (covered && result != expected) {
				return false;
			}
			expected = result;
			covered = true;
		}
		if (!covered) {
			return false;
		}
		if (!row) {
			*value = expected;
		} else {
			constant &= expected == *value;
		}
		for (p = 0; p < state->npaths; p++) {
			if (values[state->roots[p]] != expected) {
				candidates &= ~(1U << p);
			}
		}
		if (!constant && !candidates) {
			return false;
		}
	}
	*id = 0;
	if (constant) {
		return true;
	}
	// A cheap existing path expression may be valid for all inputs, even
	// though the other arm is equal only under its own condition.
	for (p = 0; p < state->npaths; p++) {
		const ut16 node = state->roots[p];
		if ((candidates & (1U << p)) && state->nodes[node].cost <= ops
				&& (!*id || state->nodes[node].cost < state->nodes[*id].cost)) {
			*id = node;
		}
	}
	return *id != 0;
}

// Guard equalities are local to one replay. Congruence over pure word
// operations preserves them without enumerating all bits of the inputs.
static ut16 mba_guard_find(ut16 *parent, ut16 id) {
	while (parent[id] != id) {
		parent[id] = parent[parent[id]];
		id = parent[id];
	}
	return id;
}

static bool mba_guard_union(ut16 *parent, ut16 a, ut16 b) {
	a = mba_guard_find (parent, a);
	b = mba_guard_find (parent, b);
	if (a == b) {
		return false;
	}
	parent[R_MAX (a, b)] = R_MIN (a, b);
	return true;
}

static bool mba_path_congruent(const MbaState *state, int path, ut16 reference) {
	if (state->roots[path] == reference) {
		return true;
	}
	const ut16 end = state->ends[state->npaths - 1];
	const ut16 zero = end; // A separate zero class; node 0 is opaque.
	ut16 parent[MBA_NODES + 1];
	int i;
	for (i = 0; i <= end; i++) {
		parent[i] = i;
	}
	bool constrained = false;
	for (i = 0; i < state->nguards; i++) {
		const ut16 test = state->predicates[path][i];
		if (!test) {
			continue;
		}
		if (state->false_arms[path] & (1U << i)) {
			mba_guard_union (parent, test, zero);
			constrained = true;
		} else {
			// A nonzero result masked to one bit equals that bit.
			const MbaNode *n = &state->nodes[test];
			if (n->op == '&') {
				const ut16 mask = state->nodes[n->a].op == 'n'? n->a: n->b;
				const MbaNode *m = &state->nodes[mask];
				if (m->op == 'n' && m->literal && !(m->literal & (m->literal - 1))) {
					mba_guard_union (parent, test, mask);
					constrained = true;
				}
			}
		}
	}
	if (!constrained) {
		return false;
	}
	// Bounded fixed point: a late equality can change an earlier class.
	// Keys encode exact operand classes; the hash is only a lookup aid.
	int pass;
	for (pass = 0; pass < MBA_BRANCH_BITS + 1; pass++) {
		ut16 slots[MBA_NODES * 2] = {0};
		ut32 keys[MBA_NODES * 2];
		bool changed = false;
		for (i = 1; i < end; i++) {
			const MbaNode *n = &state->nodes[i];
			if (n->op == 'i') {
				continue;
			}
			if (n->op == 'n' && !n->literal) {
				changed |= mba_guard_union (parent, i, zero);
				continue;
			}
			ut16 a = 0, b = 0;
			if (n->op != 'n') {
				const ut16 z = mba_guard_find (parent, zero);
				a = mba_guard_find (parent, n->a);
				b = mba_guard_find (parent, n->b);
				if (mba_guard_find (parent, i) == z) {
					if (n->op == '-' || n->op == '^') {
						changed |= mba_guard_union (parent, a, b);
					} else if (n->op == '|') {
						changed |= mba_guard_union (parent, a, zero);
						changed |= mba_guard_union (parent, b, zero);
					}
				}
				if ((a == b && (n->op == '-' || n->op == '^'))
						|| ((a == z || b == z) && (n->op == '&' || n->op == '*'))) {
					changed |= mba_guard_union (parent, i, zero);
					continue;
				}
				if ((a == z && strchr ("+-^|<>", n->op)) || (a == b && strchr ("&|", n->op))) {
					changed |= mba_guard_union (parent, i, b);
					continue;
				}
				if (b == z && strchr ("+^|", n->op)) {
					changed |= mba_guard_union (parent, i, a);
					continue;
				}
				if (strchr ("+*&|^", n->op) && a > b) {
					const ut16 tmp = a;
					a = b;
					b = tmp;
				}
			}
			const ut64 literal = n->op == 'n'? n->literal: 0;
			const ut32 key = ((ut32)(ut8)n->op << 18) | ((ut32)a << 9) | b;
			unsigned slot = (n->op * 31U + a * 17U + b * 7U + literal + (literal >> 32)) % R_ARRAY_SIZE (slots);
			while (slots[slot]) {
				if (keys[slot] == key && (n->op != 'n' || state->nodes[slots[slot]].literal == literal)) {
					changed |= mba_guard_union (parent, i, slots[slot]);
					break;
				}
				slot = (slot + 1) % R_ARRAY_SIZE (slots);
			}
			if (!slots[slot]) {
				slots[slot] = i;
				keys[slot] = key;
			}
		}
		if (mba_guard_find (parent, state->roots[path]) == mba_guard_find (parent, reference)) {
			return true;
		}
		if (!changed) {
			break;
		}
	}
	return false;
}

static ut16 mba_guarded_congruence(const MbaState *state, int ops) {
	if (state->npaths < 2 || state->bits != 64 || state->memory) {
		return 0;
	}
	// Try the cheapest reference and one alternative. This caps the
	// congruence work even when the slice explores eight paths.
	ut16 refs[2] = {0};
	int p;
	for (p = 0; p < state->npaths; p++) {
		const ut16 root = state->roots[p];
		if (root == refs[0] || root == refs[1] || state->nodes[root].cost > ops) {
			continue;
		}
		if (!refs[0] || state->nodes[root].cost < state->nodes[refs[0]].cost) {
			refs[1] = refs[0];
			refs[0] = root;
		} else if (!refs[1] || state->nodes[root].cost < state->nodes[refs[1]].cost) {
			refs[1] = root;
		}
	}
	int i;
	for (i = 0; i < 2 && refs[i]; i++) {
		int p;
		for (p = 0; p < state->npaths; p++) {
			if (!mba_path_congruent (state, p, refs[i])) {
				break;
			}
		}
		if (p == state->npaths) {
			return refs[i];
		}
	}
	return 0;
}

// In the lifted basis the additive and intersection parts of OR/XOR
// must use the same word coordinates, including any propagated carries.
static void mba_add_column(MbaAlgebra *alg, MbaForm *sum, const MbaForm *src) {
	if (alg->lift && !src->columns) {
		mba_accumulate (alg, sum, mba_column (alg, src, 0));
	} else {
		mba_add_form (alg, sum, src, 1);
	}
}

// Search the seven Boolean directions on two bits, up to complement.
// At most two weighted directions are considered; solving from the
// exclusive and intersecting rows requires no division modulo 2^w.
static ut16 mba_wordpoly_extract(MbaAlgebra *alg, const ut64 *coef, ut16 x, ut16 y, ut16 best) {
	if (alg->nodes[best].cost <= 1 || alg->nnodes > MBA_NODES - 16) {
		return best;
	}
	const ut64 values[] = { coef[1], coef[2], (coef[1] + coef[2] + coef[3]) & alg->mask };
	const ut8 costs[] = {0, 2, 2, 1, 1, 0, 0, 1};
	// Direction 3 is XOR, 4 is AND; singles 1 and 2 are exclusive bits.
	unsigned a, b, af = 0, bf = 0;
	ut64 ac = 0, bc = 0, constant = 0;
	int cost = alg->nodes[best].cost;
	for (a = 1; a < 8; a++) {
		for (b = a + 1; b < 8; b++) {
			// Distinct Boolean masks have rank two over the integers.
			ut64 x = 0, y = 0;
			const unsigned only_a = a & ~b, only_b = b & ~a, both = a & b;
			if (only_a) {
				x = values[r_bits_ctz32 (only_a)];
			}
			if (only_b) {
				y = values[r_bits_ctz32 (only_b)];
			}
			if (!only_a) {
				x = (values[r_bits_ctz32 (both)] - y) & alg->mask;
			} else if (!only_b) {
				y = (values[r_bits_ctz32 (both)] - x) & alg->mask;
			}
			unsigned i;
			for (i = 0; i < 3; i++) {
				if ((((a & (1U << i)? x: 0) + (b & (1U << i)? y: 0)) & alg->mask) != values[i]) {
					break;
				}
			}
			if (i != 3) {
				continue;
			}
			unsigned polarity;
			for (polarity = 0; polarity < 4; polarity++) {
				const bool na = polarity & 1, nb = polarity & 2;
				const ut64 u = na? (0 - x) & alg->mask: x, v = nb? (0 - y) & alg->mask: y;
				// ~F = -1-F, so complementing a direction subtracts
				// its original coefficient from the constant.
				const ut64 c = (coef[0] - (na? x: 0) - (nb? y: 0)) & alg->mask;
				const int items = !!u + !!v + !!c;
				const int n = (u? costs[a] + na + (u != 1): 0)
					+ (v? costs[b] + nb + (v != 1): 0) + R_MAX (0, items - 1);
				if (n < cost) {
					cost = n;
					af = a | (na? 8: 0);
					bf = b | (nb? 8: 0);
					ac = u;
					bc = v;
					constant = c;
				}
			}
		}
	}
	if (!af) {
		return best;
	}
	const ut16 ones = mba_number (alg, alg->mask);
	ut16 id = 0;
	unsigned i;
	for (i = 0; i < 2; i++) {
		const ut64 c = i? bc: ac;
		const unsigned f = i? bf: af;
		if (!c) {
			continue;
		}
		ut16 term;
		switch (f & 7) {
		case 1: term = mba_intern (alg, '&', x, mba_intern (alg, '^', y, ones, 0), 0); break;
		case 2: term = mba_intern (alg, '&', y, mba_intern (alg, '^', x, ones, 0), 0); break;
		case 3: term = mba_intern (alg, '^', x, y, 0); break;
		case 4: term = mba_intern (alg, '&', x, y, 0); break;
		case 5: term = x; break;
		case 6: term = y; break;
		default: term = mba_intern (alg, '|', x, y, 0); break;
		}
		if (f & 8) {
			term = mba_intern (alg, '^', term, ones, 0);
		}
		if (c != 1) {
			term = mba_intern (alg, '*', term, mba_number (alg, c), 0);
		}
		id = id? mba_intern (alg, '+', id, term, 0): term;
	}
	if (constant || !id) {
		const ut16 c = mba_number (alg, constant);
		id = id? mba_intern (alg, '+', id, c, 0): c;
	}
	return !alg->failed && alg->nodes[id].cost < alg->nodes[best].cost? id: best;
}

// Re-synthesize an affine form over two complete input words. This is
// valid only when every term uses the entire word (no partial mask).
static ut16 mba_affine_pair(MbaAlgebra *alg, const MbaForm *p, ut16 id) {
	if (!p->count || p->count > 3 || alg->nodes[id].cost <= 2) {
		return id;
	}
	ut64 factors = 0;
	int i;
	for (i = 0; i < p->count; i++) {
		const MbaTerm *t = &alg->terms[p->first + i];
		if (t->mask != alg->mask) {
			return id;
		}
		factors |= t->factors;
	}
	if (r_bits_popcount64 (factors) != 2) {
		return id;
	}
	const unsigned a = r_bits_ctz64 (factors);
	const unsigned b = r_bits_ctz64 (factors & (factors - 1));
	const ut16 x = alg->atoms[a], y = alg->atoms[b];
	if (alg->nodes[x].cost || alg->nodes[y].cost) {
		return id;
	}
	ut64 coef[4] = {p->constant};
	for (i = 0; i < p->count; i++) {
		const MbaTerm *t = &alg->terms[p->first + i];
		coef[((t->factors >> a) & 1) | (((t->factors >> b) & 1) << 1)] = t->coefficient;
	}
	return mba_wordpoly_extract (alg, coef, x, y, id);
}

// A lifted bitwise boundary may retain an arithmetic word as one atom.
// Once the outer algebra cancels the bitwise intersections, its remaining
// whole-word terms can be substituted back into the arithmetic basis.
static void mba_unlift(MbaAlgebra *alg, MbaForm *dest, const MbaForm *src,
		const MbaForm *forms, const ut16 *aliases, ut64 scale, ut64 seen) {
	dest->constant = (dest->constant + scale * src->constant) & alg->mask;
	int i;
	for (i = 0; i < src->count && !alg->failed; i++) {
		MbaTerm t = alg->terms[src->first + i];
		t.coefficient *= scale;
		const ut64 f = t.factors;
		const unsigned atom = r_bits_ctz64 (f);
		if (t.mask == alg->mask && !(f & (f - 1)) && !(seen & f) && aliases[atom]) {
			if (--alg->budget < 0) {
				alg->failed = true;
				return;
			}
			mba_unlift (alg, dest, &forms[aliases[atom]], forms, aliases, t.coefficient, seen | f);
		} else {
			mba_accumulate (alg, dest, t);
		}
	}
}

static MBA_NOINLINE ut16 mba_unlift_result(MbaAlgebra *alg, const MbaForm *forms,
		const bool *live, ut16 root, int used, ut16 best) {
	ut16 aliases[64] = {0};
	ut64 restorable = 0;
	int i;
	for (i = 1; i < root; i++) {
		if (!live[i] || forms[i].columns || !forms[i].count) {
			continue;
		}
		const unsigned index = alg->index[forms[i].best];
		if (index && !aliases[index - 1]) {
			aliases[index - 1] = i;
			restorable |= 1ULL << (index - 1);
		}
	}
	const MbaForm *p = &forms[root];
	for (i = 0; i < p->count; i++) {
		const MbaTerm *t = &alg->terms[p->first + i];
		if (t->mask == alg->mask && !(t->factors & (t->factors - 1)) && (t->factors & restorable)) {
			break;
		}
	}
	if (i == p->count) {
		return best;
	}
	MbaAlgebra trial = *alg;
	MbaForm sum = { .first = used };
	mba_unlift (&trial, &sum, &forms[root], forms, aliases, 1, 0);
	if (!trial.failed) {
		ut16 id = mba_extract (&trial, &sum, best);
		if (!trial.failed) {
			id = mba_affine_pair (&trial, &sum, id);
		}
		if (!trial.failed && trial.nodes[id].cost < alg->nodes[best].cost) {
			*alg = trial;
			return id;
		}
	}
	return best;
}

// A uniform affine form is bit-local exactly when its Boolean column
// polynomial takes only 0 or 1. Check the complete small support, not
// sample words. This recovers correlations after a carry-producing island
// reduces to an OR/XOR/AND expression over previously known words.
static bool mba_uniform_columns(const MbaAlgebra *alg, const MbaForm *p) {
	if (p->constant && p->constant != alg->mask) {
		return false;
	}
	ut64 factors = 0;
	int i;
	for (i = 0; i < p->count; i++) {
		const MbaTerm *t = &alg->terms[p->first + i];
		if (t->mask != alg->mask) {
			return false;
		}
		factors |= t->factors;
	}
	if (r_bits_popcount64 (factors) > 4) {
		return false;
	}
	ut64 row = factors;
	do {
		ut64 v = !!p->constant;
		for (i = 0; i < p->count; i++) {
			const MbaTerm *t = &alg->terms[p->first + i];
			if ((row & t->factors) == t->factors) {
				v += t->coefficient;
			}
		}
		if ((v & alg->mask) > 1) {
			return false;
		}
		row = (row - 1) & factors;
	} while (row != factors);
	return true;
}

// If an arithmetic word already appears inside a Boolean intersection
// on the other side, preserve that shared coordinate for the sum. For
// example B-(B&A) is a Boolean column (B&~A), even when B itself carries.
static void mba_add_recover(MbaAlgebra *alg, MbaForm *dest, const MbaForm *src, const MbaForm *other, ut64 scale) {
	const unsigned index = alg->index[src->best];
	if (!src->columns && index) {
		const ut64 atom = 1ULL << (index - 1);
		int i;
		for (i = 0; i < other->count; i++) {
			if (alg->terms[other->first + i].factors & atom) {
				mba_accumulate (alg, dest, (MbaTerm){ atom, alg->mask, scale });
				return;
			}
		}
	}
	mba_add_form (alg, dest, src, scale);
}

// Restore complete word definitions at an arithmetic boundary, before
// another Boolean island treats the value as opaque. The old form is
// untouched unless the bounded expansion fits the remaining arena.
static void mba_restore_form(MbaAlgebra *alg, MbaForm *p, const MbaForm *forms, const ut16 *aliases, ut64 restorable, bool preserve_columns) {
	if (!restorable || !p->count || p->count > 8) {
		return;
	}
	int i;
	for (i = 0; i < p->count; i++) {
		const MbaTerm *t = &alg->terms[p->first + i];
		if (t->mask == alg->mask && !(t->factors & (t->factors - 1)) && (t->factors & restorable)) {
			break;
		}
	}
	if (i == p->count) {
		return;
	}
	if (preserve_columns && mba_uniform_columns (alg, p)) {
		p->columns = true;
		return;
	}
	const int budget = alg->budget;
	MbaForm sum = { .first = p->first + p->count };
	mba_unlift (alg, &sum, p, forms, aliases, 1, 0);
	if (alg->failed || sum.count > R_MIN (8, p->count + 2)) {
		alg->failed = false;
		alg->budget = R_MAX (0, budget - 1);
		return;
	}
	memmove (alg->terms + p->first, alg->terms + sum.first, sum.count * sizeof (MbaTerm));
	p->constant = sum.constant;
	p->count = sum.count;
	p->columns = false;
}

static inline FUNC_ATTR_ALWAYS_INLINE ut16 mba_sparse_mode(MbaAlgebra *alg, const MbaState *state, const bool *live, ut16 root, bool join, const ut64 *need, bool recover, MbaSignatureResult *signature) {
	MbaForm forms[MBA_NODES];
	forms[0] = (MbaForm){0};
	ut16 aliases[64];
	ut64 restorable = 0;
	if (recover) {
		memset (aliases, 0, sizeof (aliases));
	}
	bool unrestricted = false;
	int i, used = 0;
	for (i = 1; i <= root; i++) {
		if (!live[i]) {
			continue;
		}
		const MbaNode *n = &state->nodes[i];
		MbaForm p = { .first = used };
		if (!need[i]) {
			p.best = mba_number (alg, 0);
			p.columns = true;
		} else if (n->op == 'i') {
			if (alg->nnodes == MBA_NODES) {
				return 0;
			}
			unrestricted |= need[i] == alg->mask;
			p.best = alg->nnodes++;
			alg->nodes[p.best] = *n;
			p.columns = true;
			mba_accumulate (alg, &p, (MbaTerm){ mba_atom (alg, p.best), alg->mask, 1 });
		} else if (n->op == 'n') {
			p.constant = n->literal & alg->mask;
			if (!(p.constant & need[i])) {
				p.constant = 0;
			}
			p.best = mba_number (alg, p.constant);
			p.columns = true;
		} else {
			MbaForm *a = &forms[n->a], *b = &forms[n->b];
			char op = n->op;
			// The bottom bit is a Boolean ring even for nonlinear products.
			if (need[i] == 1) {
				if (op == '*') {
					op = '&';
				} else if (op == '+' || op == '-') {
					op = '^';
				}
			}
			const MbaForm *reuse = NULL;
			if (op == '&' || op == '|' || op == '^') {
				if (recover) {
					if (!a->columns && a->count <= 8 && mba_uniform_columns (alg, a)) {
						a->columns = true;
					}
					if (!b->columns && b->count <= 8 && mba_uniform_columns (alg, b)) {
						b->columns = true;
					}
				}
				reuse = mba_reuse (state, forms, op, a, b, need[i]);
				if (!reuse) {
					reuse = mba_reuse (state, forms, op, b, a, need[i]);
				}
			}
			if (reuse) {
				forms[i] = *reuse;
				continue;
			}
			ut16 raw = 0;
			switch (op) {
			case '<':
			case '>': {
				const MbaNode *shift = &state->nodes[n->a];
				if (shift->op == 'n' && op == '<') {
					mba_add_form (alg, &p, b, 1ULL << a->constant);
				} else if (shift->op == 'n' && !b->count) {
					p.constant = b->constant >> a->constant;
				} else {
					// Variable counts and shifts across carries stay exact, opaque atoms.
					raw = mba_intern (alg, op, a->best, b->best, 0);
					mba_accumulate (alg, &p, (MbaTerm){ mba_atom (alg, raw), alg->mask, 1 });
					p.columns = true;
				}
				break;
			}
			case '*':
				mba_product (alg, &p, a, b);
				break;
			case '+':
			case '-':
				if (recover) {
					mba_add_recover (alg, &p, a, b, op == '+'? 1: UT64_MAX);
					mba_add_recover (alg, &p, b, a, 1);
				} else {
					mba_add_form (alg, &p, a, op == '+'? 1: UT64_MAX);
					mba_add_form (alg, &p, b, 1);
				}
				break;
			case '&':
				mba_intersect (alg, &p, a, b, 1);
				p.columns = true;
				break;
			case '|':
			case '^':
				p.xor_def = op == '^'? i: 0;
				if (a->best == b->best) {
					break;
				}
				alg->alternate |= !a->columns || !b->columns;
				mba_add_column (alg, &p, a);
				mba_add_column (alg, &p, b);
				mba_intersect (alg, &p, a, b, op == '|'? UT64_MAX: UT64_MAX - 1);
				p.columns = alg->lift || (a->columns && b->columns);
				break;
			default:
				return 0;
			}
			if (alg->failed) {
				return 0;
			}
			if (recover) {
				if (op == '&' || op == '|' || op == '^') {
					int k = 0;
					while (k < p.count) {
						MbaTerm *t = &alg->terms[p.first + k];
						if (mba_lowbit_zero (alg, t->factors)) {
							*t = alg->terms[p.first + --p.count];
						} else {
							k++;
						}
					}
					const unsigned ai = alg->index[a->best], bi = alg->index[b->best];
					if (ai && !a->columns && !aliases[ai - 1]) {
						aliases[ai - 1] = n->a;
						restorable |= 1ULL << (ai - 1);
					}
					if (bi && !b->columns && !aliases[bi - 1]) {
						aliases[bi - 1] = n->b;
						restorable |= 1ULL << (bi - 1);
					}
					if (p.count == 1) {
						mba_restore_form (alg, &p, forms, aliases, restorable, false);
					}
				} else if (op == '+' || op == '-' || op == '*') {
					mba_restore_form (alg, &p, forms, aliases, restorable, true);
				}
			}
			// At a join, canonicalize the offset modulo the observed carry prefix.
			// Keep bit-local expansions intact: their coefficients also encode columns.
			if (join && (op == '+' || op == '-' || op == '*')) {
				p.constant &= UT64_MAX >> r_bits_clz64 (need[i]);
			}
			// An arithmetic island may have reduced to a conjunction or
			// its bitwise complement. Recover column locality at this cut.
			if (p.count == 1 && !p.columns) {
				const ut64 c = alg->terms[p.first].coefficient;
				const bool column = (!p.constant && c == 1) || (p.constant == alg->mask && c == alg->mask);
				alg->alternate |= column;
				p.columns = column && alg->lift;
			}
			p.columns |= !p.count;
			// Constants and single whole-word atoms are already optimal.
			// Do not allocate a dead raw node merely to compare its cost.
			if (!p.count) {
				p.best = mba_number (alg, p.constant);
			} else {
				const MbaTerm *term = &alg->terms[p.first];
				if (p.count == 1 && !p.constant && term->coefficient == 1 && term->mask == alg->mask
						&& !(term->factors & (term->factors - 1))) {
					p.best = alg->atoms[r_bits_ctz64 (term->factors)];
				} else {
					if (!raw) {
						raw = mba_intern (alg, op, a->best, b->best, 0);
					}
					p.best = mba_extract (alg, &p, raw);
				}
			}
			// Stop distributing a dense subexpression. Its exact word is
			// still a valid independent factor in the enclosing expression.
			if (p.count > MBA_CUT) {
				p.constant = p.count = 0;
				p.columns = true;
				mba_accumulate (alg, &p, (MbaTerm){ mba_atom (alg, p.best), alg->mask, 1 });
			}
		}
		if (alg->failed) {
			return 0;
		}
		used += p.count;
		forms[i] = p;
	}
	ut16 best = forms[root].best;
	if (state->pure && !join && !alg->failed) {
		best = mba_affine_pair (alg, &forms[root], best);
	}
	if (alg->lift && !alg->failed && alg->nodes[best].cost > 2 && forms[root].count >= 2 && root >= 32) {
		const MbaForm *p = &forms[root];
		for (i = 0; i < p->count; i++) {
			const MbaTerm *t = &alg->terms[p->first + i];
			if (t->mask == alg->mask && !(t->factors & (t->factors - 1))
					&& alg->nodes[alg->atoms[r_bits_ctz64 (t->factors)]].a) {
				best = mba_unlift_result (alg, forms, live, root, used, best);
				break;
			}
		}
	}
	ut64 residue;
	if (!unrestricted && forms[root].count && mba_residue (state, need, root, &alg->budget, &residue) == MBA_RESIDUE_CONSTANT) {
		best = mba_number (alg, residue);
	}
	if (join) {
		// The synthetic root is the OR of pairwise differences. It is
		// zero iff all feasible (and conservatively extra) paths agree.
		ut16 candidate = forms[state->roots[0]].best;
		bool same = true;
		for (i = 1; i < state->npaths; i++) {
			const ut16 next = forms[state->roots[i]].best;
			same &= next == candidate;
			if (alg->nodes[next].cost < alg->nodes[candidate].cost) {
				candidate = next;
			}
		}
		if (!same && (alg->nodes[best].op != 'n' || alg->nodes[best].literal)) {
			return 0;
		}
		best = candidate;
	}
	if (signature && best && !alg->failed && alg->nodes[best].cost >= 6
			&& root >= 20 && forms[root].count >= 3
			&& mba_signature_eligible (alg, &forms[root], true)) {
		// The original sparse answer and its metadata stay intact.
		mba_sparse_signature (alg, &forms[root], best, signature);
	}
	return best;
}

static ut16 mba_sparse(MbaAlgebra *alg, const MbaState *state, const bool *live, ut16 root, bool join, const ut64 *need, MbaSignatureResult *signature) {
	return mba_sparse_mode (alg, state, live, root, join, need, false, signature);
}

static MBA_NOINLINE ut16 mba_sparse_recover(MbaAlgebra *alg, const MbaState *state, const bool *live, ut16 root, const ut64 *need) {
	return mba_sparse_mode (alg, state, live, root, false, need, true, NULL);
}

// Known-one/known-zero facts over the observed word. Carry bounds are
// monotone in the unsigned lower prefix, so the two endpoint adders
// conservatively bound every carry bit without enumerating inputs.
typedef struct {
	ut64 zero, one;
} MbaKnown;

static ut64 mba_carries(ut64 a, ut64 b, bool carry) {
	const ut64 sum = a + b + carry;
	return (((a & b) | ((a | b) & ~sum)) << 1) | carry;
}

static MbaKnown mba_known_op(char op, MbaKnown a, MbaKnown b, ut64 mask) {
	const ut64 ak = a.zero | a.one, bk = b.zero | b.one;
	switch (op) {
	case '&': return (MbaKnown){ a.zero | b.zero, a.one & b.one };
	case '|': return (MbaKnown){ a.zero & b.zero, a.one | b.one };
	case '^':
		return (MbaKnown){ (a.zero & b.zero) | (a.one & b.one), (a.zero & b.one) | (a.one & b.zero) };
	case '-':
	case '+': {
		const bool sub = op == '-';
		if (sub) {
			const ut64 tmp = a.zero;
			a.zero = a.one;
			a.one = tmp;
		}
		const ut64 lo = mba_carries (a.one, b.one, sub);
		const ut64 hi = mba_carries (~a.zero & mask, ~b.zero & mask, sub);
		const ut64 known = ak & bk & ~(lo ^ hi) & mask;
		const ut64 one = (a.one ^ b.one ^ lo) & known;
		return (MbaKnown){ known ^ one, one };
	}
	case '*': {
		const ut64 ax = ~a.zero & mask, bx = ~b.zero & mask;
		if (!ax || !bx) {
			return (MbaKnown){ mask, 0 };
		}
		const unsigned trailing = R_MIN (64, r_bits_ctz64 (ax) + r_bits_ctz64 (bx));
		const ut64 low = trailing == 64? UT64_MAX: (1ULL << trailing) - 1;
		MbaKnown k = { low & mask, 0 };
		if (bx <= mask / ax) {
			// The product cannot wrap: all values share the common prefix
			// of the unsigned minimum and maximum products.
			const ut64 min = a.one * b.one, max = ax * bx;
			const ut64 different = min ^ max;
			const ut64 unknown = different? UT64_MAX >> r_bits_clz64 (different): 0;
			const ut64 known = mask & ~unknown;
			k.zero |= known & ~min;
			k.one = known & min;
		}
		return k;
	}
	case '<': case '>':
		if (ak == mask) {
			if (a.one >= 64) {
				return (MbaKnown){ mask, 0 };
			}
			const unsigned n = a.one;
			if (op == '<') {
				return (MbaKnown){ ((b.zero << n) | ((1ULL << n) - 1)) & mask, (b.one << n) & mask };
			}
			if (mask == UT64_MAX) {
				return (MbaKnown){ (b.zero >> n) | ~(UT64_MAX >> n), b.one >> n };
			}
		}
		break;
	}
	return (MbaKnown){0};
}

static ut16 mba_known_apply(MbaAlgebra *alg, MbaKnown *known, char op, ut16 a, ut16 b) {
	const MbaKnown x = known[a], y = known[b];
	const ut64 mask = alg->mask, may_a = ~x.zero & mask, may_b = ~y.zero & mask;
	const MbaKnown k = mba_known_op (op, x, y, mask);
	ut16 id = 0;
	if ((k.zero | k.one) == mask) {
		id = mba_number (alg, k.one);
	} else if (op == '&') {
		if (!(may_a & ~y.one)) {
			id = a;
		} else if (!(may_b & ~x.one)) {
			id = b;
		}
	} else if (op == '|') {
		if (!(may_a & ~y.one)) {
			id = b;
		} else if (!(may_b & ~x.one)) {
			id = a;
		}
	} else if (op == '^' || op == '+') {
		if (!may_a) {
			id = b;
		} else if (!may_b) {
			id = a;
		} else if (op == '^' && a == b) {
			id = mba_number (alg, 0);
		} else if (op == '+' && !(may_a & may_b)) {
			op = '|'; // No carry at any bit.
		}
	} else if (op == '-') {
		if (!may_a) {
			id = b;
		} else if (a == b) {
			id = mba_number (alg, 0);
		}
	} else if (op == '*') {
		if (x.one == 1 && may_a == 1) {
			id = b;
		} else if (y.one == 1 && may_b == 1) {
			id = a;
		}
	} else if ((op == '<' || op == '>') && !may_a) {
		id = b;
	}
	if (!id && (op == '&' || op == '|')) {
		// Absorption is valid for whole words, not just independent bits.
		const char dual = op == '&'? '|': '&';
		const MbaNode *an = &alg->nodes[a], *bn = &alg->nodes[b];
		if (an->op == dual && (an->a == b || an->b == b)) {
			id = b;
		} else if (bn->op == dual && (bn->a == a || bn->b == a)) {
			id = a;
		}
		if (!id && op == '&') {
			// A mask can discard either whole operand of an OR. The
			// remaining operand may still need the same mask.
			int side;
			for (side = 0; side < 2 && !id; side++) {
				const ut16 m = side? b: a, value = side? a: b;
				const MbaNode *n = &alg->nodes[value];
				if (n->op != '|' || alg->nodes[m].op != 'n') {
					continue;
				}
				const ut64 bits = alg->nodes[m].literal;
				int j;
				for (j = 0; j < 2; j++) {
					const ut16 dead = j? n->a: n->b, live = j? n->b: n->a;
					if (!(bits & ~known[dead].zero)) {
						id = !(~bits & ~known[live].zero & mask)? live: mba_intern (alg, '&', m, live, 0);
						break;
					}
				}
			}
		}
	}
	if (!id) {
		id = mba_intern (alg, op, a, b, 0);
	}
	if (id) {
		known[id].zero |= k.zero & mask;
		known[id].one |= k.one & mask;
	}
	return id;
}

static ut16 mba_known_reduce(MbaAlgebra *alg, const MbaNode *nodes, ut16 root, ut64 mask, MbaTerm *terms, int budget) {
	bool live[MBA_NODES] = {0}, potential = false;
	live[root] = true;
	int i;
	for (i = root; i > 0; i--) {
		if (live[i] && nodes[i].op != 'n' && nodes[i].a) {
			const MbaNode *n = &nodes[i], *a = &nodes[n->a], *b = &nodes[n->b];
			if (n->op == '>' && mask != UT64_MAX) {
				return 0;
			}
			live[n->a] = live[n->b] = true;
			potential |= ((n->op == '&' || n->op == '|')
					&& ((a->op != 'i' && a->op != 'n') || (b->op != 'i' && b->op != 'n')))
				|| (n->op == '+' && ((a->op == 'n' && !a->literal) || (b->op == 'n' && !b->literal)));
		}
	}
	if (!potential) {
		return 0;
	}
	mba_alg_init (alg, terms, mask, budget, false);
	ut16 map[MBA_NODES] = {0};
	MbaKnown known[MBA_NODES] = {{0}};
	for (i = 1; i <= root; i++) {
		if (!live[i]) {
			continue;
		}
		const MbaNode *n = &nodes[i];
		ut16 id;
		if (n->op == 'i') {
			if (alg->nnodes == MBA_NODES) {
				return 0;
			}
			id = alg->nnodes++;
			alg->nodes[id] = *n;
		} else if (n->op == 'n') {
			id = mba_number (alg, n->literal);
			known[id].one = n->literal & alg->mask;
			known[id].zero = ~n->literal & alg->mask;
		} else {
			if (!map[n->a] || !map[n->b]) {
				return 0;
			}
			id = mba_known_apply (alg, known, n->op, map[n->a], map[n->b]);
		}
		if (!id || alg->failed) {
			return 0;
		}
		map[i] = id;
	}
	return map[root];
}

// Recover a complete function of at most six demanded input bits. Unlike
// the residue-only test, retain nonconstant effects, including interactions
// created by carries or nonlinear multiplication. The subset transform is
// over individual Boolean (0/1) input bits, not over whole input words.
static ut16 mba_finite_reduce(MbaAlgebra *alg, const MbaState *state, ut16 root, MbaTerm *terms) {
	ut64 need[MBA_NODES] = {0};
	mba_demand (state, need, root);
	ut8 input[MBA_PACKED_INPUTS];
	ut64 toggle[MBA_PACKED_INPUTS];
	const int n = mba_support (state, need, root, input, toggle);
	if (n <= 0 || root * (1U << n) > MBA_PRODUCTS) {
		return 0;
	}
	mba_alg_init (alg, terms, state->mask, state->budget, false);
	const unsigned rows = 1U << n;
	ut64 values[MBA_NODES] = {0}, coeff[1 << MBA_PACKED_INPUTS];
	unsigned row;
	for (row = 0; row < rows; row++) {
		if (row) {
			const int flip = r_bits_ctz32 (row);
			values[input[flip]] ^= toggle[flip];
		}
		if (!mba_eval_needed (state, need, root, values)) {
			return 0;
		}
		coeff[row ^ (row >> 1)] = values[root] & alg->mask;
	}
	unsigned i;
	for (i = 1; i < rows; i *= 2) {
		unsigned j;
		for (j = 0; j < rows; j++) {
			if (j & i) {
				coeff[j] -= coeff[j ^ i];
			}
		}
	}
	ut16 regs[MBA_NODES] = {0};
	unsigned used = 0;
	unsigned r;
	for (r = 1; r < rows; r++) {
		if (coeff[r] & alg->mask) {
			used |= r;
		}
	}
	if (!used) {
		return mba_number (alg, coeff[0]);
	}
	if (!(used & (used - 1))) {
		const unsigned i = r_bits_ctz32 (used), bit = r_bits_ctz64 (toggle[i]);
		const ut64 c = coeff[used] & alg->mask;
		if (!(c & (toggle[i] - 1))) {
			// A shifted effect can operate directly on the masked bit.
			const ut16 reg = alg->nnodes++;
			alg->nodes[reg] = state->nodes[input[i]];
			ut16 id = mba_intern (alg, '&', reg, mba_number (alg, toggle[i]), 0);
			if ((c >> bit) != 1) {
				id = mba_intern (alg, '*', id, mba_number (alg, c >> bit), 0);
			}
			if (coeff[0] & alg->mask) {
				id = mba_intern (alg, '+', id, mba_number (alg, coeff[0]), 0);
			}
			return id;
		}
	}
	// Normalized bit atoms use 0/1 rather than the uniform MBA -1/0 encoding.
	int k;
	for (k = 0; k < n; k++) {
		if (!(used & (1U << k))) {
			alg->atoms[alg->natoms++] = 0;
			continue;
		}
		ut16 reg = regs[input[k]];
		if (!reg) {
			reg = regs[input[k]] = alg->nnodes++;
			alg->nodes[reg] = state->nodes[input[k]];
		}
		const unsigned bit = r_bits_ctz64 (toggle[k]);
		ut16 atom = bit? mba_intern (alg, '>', mba_number (alg, bit), reg, 0): reg;
		atom = mba_intern (alg, '&', atom, mba_number (alg, 1), 0);
		alg->atoms[alg->natoms++] = atom;
	}
	MbaForm form = { .constant = coeff[0] & alg->mask };
	for (r = 1; r < rows; r++) {
		mba_accumulate (alg, &form, (MbaTerm){ r, alg->mask, coeff[r] });
	}
	return mba_extract (alg, &form, 0);
}

static ut16 mba_dag_semilinear(MbaAlgebra *alg, const MbaState *state, ut16 root, MbaTerm *terms);

// After a solver wins, the remaining pipeline needs only the graph
// reachable through its root. Hash tables, caches and speculative nodes
// beyond that root are private to the completed pass.
static inline void mba_select_graph(MbaAlgebra *dst, const MbaAlgebra *src, ut16 root) {
	const unsigned count = root + 1;
	memcpy (dst->nodes, src->nodes, count * sizeof (MbaNode));
	dst->nnodes = count;
	dst->failed = false;
}

// Canonical affine coordinates over arbitrary complete words. This small
// normalization is deliberately separate from the Boolean column algebra:
// e.g. ~(x+y), ~x-y and -(x+y+1) must name the same complete word.
#define MBA_AFFINE_WORDS 4
typedef struct {
	ut64 constant, coef[MBA_AFFINE_WORDS];
	ut16 base[MBA_AFFINE_WORDS];
	ut8 count;
} MbaAffineWord;

static bool mba_affine_add(MbaAffineWord *dest, const MbaAffineWord *src, ut64 scale) {
	dest->constant += scale * src->constant;
	int i;
	for (i = 0; i < src->count; i++) {
		const ut16 id = src->base[i];
		const ut64 c = scale * src->coef[i];
		int j = 0;
		while (j < dest->count && dest->base[j] < id) {
			j++;
		}
		if (j < dest->count && dest->base[j] == id) {
			dest->coef[j] += c;
			if (!dest->coef[j]) {
				const int k = --dest->count - j;
				memmove (dest->coef + j, dest->coef + j + 1, k * sizeof (ut64));
				memmove (dest->base + j, dest->base + j + 1, k * sizeof (ut16));
			}
		} else if (c) {
			if (dest->count == MBA_AFFINE_WORDS) {
				return false;
			}
			const int k = dest->count++ - j;
			memmove (dest->coef + j + 1, dest->coef + j, k * sizeof (ut64));
			memmove (dest->base + j + 1, dest->base + j, k * sizeof (ut16));
			dest->base[j] = id;
			dest->coef[j] = c;
		}
	}
	return true;
}

static ut16 mba_affine_emit(MbaAlgebra *alg, const MbaAffineWord *p) {
	if (!p->count) {
		return mba_number (alg, p->constant);
	}
	bool negative = true;
	int i;
	for (i = 0; i < p->count; i++) {
		negative &= p->coef[i] > (UT64_MAX >> 1);
	}
	const bool complement = negative && p->constant == UT64_MAX;
	const bool negate = negative && !p->constant;
	const ut64 flip = (complement || negate)? UT64_MAX: 1;
	const ut64 c = complement? 0: p->constant;
	ut16 sum[2] = {0};
	for (i = 0; i < p->count + !!c; i++) {
		const bool literal = i == p->count;
		const ut64 k = literal? c: p->coef[i] * flip;
		const bool neg = k > (UT64_MAX >> 1);
		const ut64 magnitude = neg? 0 - k: k;
		ut16 id = literal? mba_number (alg, magnitude): p->base[i];
		if (!literal && magnitude != 1) {
			id = mba_intern (alg, '*', id, mba_number (alg, magnitude), 0);
		}
		sum[neg] = sum[neg]? mba_intern (alg, '+', sum[neg], id, 0): id;
	}
	ut16 id = sum[0]? sum[0]: mba_number (alg, 0);
	if (sum[1]) {
		id = mba_intern (alg, '-', sum[1], id, 0);
	}
	if (complement) {
		id = mba_intern (alg, '^', id, mba_number (alg, UT64_MAX), 0);
	} else if (negate) {
		id = mba_intern (alg, '-', id, mba_number (alg, 0), 0);
	}
	return id;
}

// A negative isolated low bit is the mask of all bits at or above it.
// Consequently x & -(x & -x) is precisely x, including x == 0.
static ut16 mba_lowbit_base(const MbaAlgebra *alg, ut16 id) {
	const MbaNode *n = &alg->nodes[id];
	if (n->op != '&') {
		return 0;
	}
	ut64 scale;
	if (mba_scale_base (alg, n->a, &scale) == n->b && scale == alg->mask) {
		return n->b;
	}
	if (mba_scale_base (alg, n->b, &scale) == n->a && scale == alg->mask) {
		return n->a;
	}
	return 0;
}

// Any conjunction containing x (or -x) is a subset of the mask
// -(x&-x), even when the other factors are arbitrary complete words.
static bool mba_has_high_factor(const MbaAlgebra *alg, ut16 id, ut16 x, int depth) {
	ut64 scale;
	if (mba_scale_base (alg, id, &scale) == x && (scale == 1 || scale == alg->mask)) {
		return true;
	}
	const MbaNode *n = &alg->nodes[id];
	return depth && n->op == '&' && (mba_has_high_factor (alg, n->a, x, depth - 1)
		|| mba_has_high_factor (alg, n->b, x, depth - 1));
}

static bool mba_lowbit_mask(const MbaAlgebra *alg, ut16 value, ut16 mask) {
	ut64 scale;
	const ut16 low = mba_scale_base (alg, mask, &scale);
	const ut16 x = scale == alg->mask? mba_lowbit_base (alg, low): 0;
	return x && mba_has_high_factor (alg, value, x, 4);
}

// B=q|T, q=x&-x, with T contained in -(q), has the isolated bit
// set and every lower bit clear. Subtracting one clears q and sets
// only the lower bits. Also -x with q removed equals ~x & (x|-x).
static ut16 mba_lowbit_decrement(MbaAlgebra *alg, ut16 id) {
	const MbaNode *n = &alg->nodes[id];
	if (n->op != '|') {
		return 0;
	}
	ut16 low = n->a, term = n->b;
	ut16 x = mba_lowbit_base (alg, low);
	if (!x) {
		low = n->b;
		term = n->a;
		x = mba_lowbit_base (alg, low);
	}
	if (!x || !mba_has_high_factor (alg, term, x, 4)) {
		return 0;
	}
	const ut16 zero = mba_number (alg, 0), ones = mba_number (alg, alg->mask);
	const ut16 high = mba_intern (alg, '|', x, mba_intern (alg, '-', x, zero, 0), 0);
	const ut16 below = mba_intern (alg, '^', high, ones, 0);
	const MbaNode *t = &alg->nodes[term];
	ut16 factor = t->op == '&'? t->a: term;
	ut16 other = t->op == '&'? t->b: 0;
	ut64 scale;
	bool negative = mba_scale_base (alg, factor, &scale) == x && scale == alg->mask;
	if (!negative && other) {
		negative = mba_scale_base (alg, other, &scale) == x && scale == alg->mask;
		if (negative) {
			const ut16 swap = factor;
			factor = other;
			other = swap;
		}
	}
	ut16 rest;
	if (negative) {
		rest = mba_intern (alg, '&', mba_intern (alg, '^', x, ones, 0), high, 0);
		if (other) {
			rest = mba_intern (alg, '&', rest, other, 0);
		}
	} else {
		rest = mba_intern (alg, '&', term, mba_intern (alg, '^', low, ones, 0), 0);
	}
	return mba_intern (alg, '|', below, rest, 0);
}

static MBA_NOINLINE ut16 mba_canonical_words(MbaAlgebra *alg, const MbaNode *nodes, const bool *live, ut16 root) {
	MbaAffineWord forms[MBA_NODES];
	ut16 map[MBA_NODES] = {0};
	int i;
	for (i = 1; i <= root; i++) {
		if (!live[i]) {
			continue;
		}
		const MbaNode *n = &nodes[i];
		MbaAffineWord p = {0};
		ut16 id = 0;
		bool affine = false;
		if (n->op == 'i') {
			if (alg->nnodes == MBA_NODES) {
				return 0;
			}
			id = alg->nnodes++;
			alg->nodes[id] = *n;
		} else if (n->op == 'n') {
			p.constant = n->literal;
			affine = true;
		} else {
			const ut16 a = map[n->a], b = map[n->b];
			if (!a || !b) {
				return 0;
			}
			const MbaAffineWord *x = &forms[n->a], *y = &forms[n->b];
			const char op = n->op;
			if (!x->count && !y->count) {
				affine = mba_eval (op, x->constant, y->constant, &p.constant);
			} else if ((op == '-' && !x->count && x->constant == 1)
					|| (op == '+' && ((!x->count && x->constant == UT64_MAX) || (!y->count && y->constant == UT64_MAX)))) {
				id = mba_lowbit_decrement (alg, x->count? a: b);
				if (!id) {
					affine = mba_affine_add (&p, y, 1) && mba_affine_add (&p, x, op == '+'? 1: UT64_MAX);
				}
			} else if (op == '+' || op == '-') {
				affine = mba_affine_add (&p, y, 1) && mba_affine_add (&p, x, op == '+'? 1: UT64_MAX);
			} else if (op == '*' && (!x->count || !y->count)) {
				affine = x->count? mba_affine_add (&p, x, y->constant): mba_affine_add (&p, y, x->constant);
			} else if (op == '^' && ((!x->count && x->constant == UT64_MAX) || (!y->count && y->constant == UT64_MAX))) {
				p.constant = UT64_MAX;
				affine = mba_affine_add (&p, x->count? x: y, UT64_MAX);
			} else if (op == '&' || op == '|' || op == '^') {
				if (a == b) {
					if (op == '^') {
						affine = true;
					} else {
						p = *x;
						id = a;
						affine = true;
					}
				} else if (op == '&' && (mba_lowbit_mask (alg, a, b) || mba_lowbit_mask (alg, b, a))) {
					const bool left = mba_lowbit_mask (alg, a, b);
					p = left? *x: *y;
					id = left? a: b;
					affine = true;
				} else {
					MbaAffineWord q = {0};
					if (mba_affine_add (&q, x, 1) && mba_affine_add (&q, y, 1)
							&& !q.count && q.constant == UT64_MAX) {
						p.constant = op == '&'? 0: UT64_MAX;
						affine = true;
					}
				}
			}
			if (!affine && !id) {
				id = mba_intern (alg, op, a, b, 0);
			}
		}
		if (affine && !id) {
			id = mba_affine_emit (alg, &p);
		} else if (!affine) {
			p = (MbaAffineWord){ .count = 1, .base = {id}, .coef = {1} };
		}
		if (!id || alg->failed) {
			return 0;
		}
		forms[i] = p;
		map[i] = id;
	}
	return map[root];
}

// Re-enter the algebra on a strictly smaller shared DAG, never on an
// expanded string. A removed carry boundary may expose another exact
// cancellation. Charge a fixed number of passes and keep only reductions.
static MBA_NOINLINE ut16 mba_refine(MbaAlgebra *alg, ut16 id, int budget, bool recover) {
	MbaState scratch;
	MbaTerm terms[MBA_TERMS];
	MbaAlgebra trial;
	bool live[MBA_NODES];
	ut64 need[MBA_NODES];
	mba_state_init (&scratch, NULL);
	scratch.bits = 64;
	scratch.mask = UT64_MAX;
	scratch.pure = true;
	int pass;
	for (pass = 0; pass < (recover? 4: 2) && alg->nodes[id].cost > (recover? 1: 2); pass++) {
		scratch.nnodes = id + 1;
		memcpy (scratch.nodes, alg->nodes, scratch.nnodes * sizeof (MbaNode));
		memset (live, 0, (id + 1) * sizeof (bool));
		live[id] = true;
		int i, repeated = 0, unique = 0;
		bool boundary = false;
		for (i = id; i > 0; i--) {
			const MbaNode *n = &scratch.nodes[i];
			if (live[i] && n->a) {
				repeated += live[n->a] || live[n->b];
				if (recover && strchr ("&|^", n->op)) {
					const MbaNode *a = &scratch.nodes[n->a], *b = &scratch.nodes[n->b];
					boundary |= strchr ("+-*", a->op) || strchr ("+-*", b->op);
				}
				live[n->a] = live[n->b] = true;
				unique++;
			}
		}
		// The tree cost can overestimate the real algebraic work.
		// Do not refine short ordinary arithmetic trees.
		if (recover? !boundary && !repeated: !repeated && unique < 8) {
			break;
		}
		memset (need, 0, sizeof (need));
		mba_demand (&scratch, need, id);
		mba_alg_init (&trial, terms, UT64_MAX, budget, recover || pass == 0);
		const ut16 next = recover? mba_sparse_recover (&trial, &scratch, live, id, need)
			: mba_sparse (&trial, &scratch, live, id, false, need, NULL);
		if (!next || trial.failed || trial.nodes[next].cost >= alg->nodes[id].cost) {
			break;
		}
		// Copy only the resulting graph; caller does not reuse the term store.
		mba_select_graph (alg, &trial, next);
		id = next;
	}
	return id;
}

// The extra column recovery pass is for uniform Boolean/affine
// islands. Partial masks and nonlinear word products already have their
// own solvers; avoid another traversal if the reduced graph has either.
static bool mba_recover_uniform(const MbaNode *nodes, ut64 mask, ut16 root) {
	ut64 seen[MBA_NODES / 64] = {0};
	ut16 todo[MBA_NODES];
	int depth = 0;
	todo[depth++] = root;
	seen[root >> 6] |= 1ULL << (root & 63);
	while (depth) {
		const MbaNode *n = &nodes[todo[--depth]];
		if (!n->a) {
			continue;
		}
		const MbaNode *a = &nodes[n->a], *b = &nodes[n->b];
		if (n->op == '*' && a->op != 'n' && b->op != 'n') {
			return false;
		}
		if ((n->op == '&' || n->op == '|' || n->op == '^')
				&& ((a->op == 'n' && a->literal && a->literal != mask)
					|| (b->op == 'n' && b->literal && b->literal != mask))) {
			return false;
		}
		ut16 child = n->a;
		int i;
		for (i = 0; i < 2; i++, child = n->b) {
			const ut64 bit = 1ULL << (child & 63);
			if (!(seen[child >> 6] & bit)) {
				seen[child >> 6] |= bit;
				todo[depth++] = child;
			}
		}
	}
	return true;
}

static MBA_NOINLINE ut16 mba_canonical_refine(MbaAlgebra *alg, ut16 id, int budget) {
	MbaTerm terms[MBA_TERMS];
	MbaAlgebra trial;
	bool live[MBA_NODES] = {0};
	live[id] = true;
	int i;
	bool mixed = false;
	for (i = id; i > 0; i--) {
		const MbaNode *n = &alg->nodes[i];
		if (!live[i] || !n->a) {
			continue;
		}
		live[n->a] = live[n->b] = true;
		if (n->op == '&' || n->op == '|' || n->op == '^') {
			const MbaNode *a = &alg->nodes[n->a], *b = &alg->nodes[n->b];
			mixed |= strchr ("+-*", a->op) || strchr ("+-*", b->op);
		}
	}
	if (!mixed) {
		return id;
	}
	mba_alg_init (&trial, terms, UT64_MAX, budget, false);
	ut16 next = mba_canonical_words (&trial, alg->nodes, live, id);
	if (!next || trial.failed) {
		return id;
	}
	if (trial.nodes[next].cost > 2 && trial.nodes[next].cost <= alg->nodes[id].cost + 4) {
		next = mba_refine (&trial, next, budget, true);
	}
	if (trial.nodes[next].cost < alg->nodes[id].cost) {
		mba_select_graph (alg, &trial, next);
		return next;
	}
	return id;
}

// A bounded exact bit-serial equivalence check for a small residual word
// DAG. Carry states, not concrete words, are enumerated: at each bit every
// possible input column is explored from every reachable state. Concrete
// evaluations below only reject unlikely candidates before this proof.
#define MBA_BIT_STATES 128
#define MBA_BIT_WORK 120000

typedef struct {
	ut16 id, a, b;
	ut8 carry;
	st8 scale;
	char op;
} MbaBitOp;

typedef struct {
	MbaBitOp ops[MBA_NODES];
	ut16 input[2], count;
	ut8 inputs, carries, stable;
	ut64 initial;
} MbaBitPlan;

static bool mba_bit_plan(const MbaAlgebra *alg, ut16 root, MbaBitPlan *p) {
	bool live[MBA_NODES] = {0};
	live[root] = true;
	int i;
	for (i = root; i > 0; i--) {
		const MbaNode *n = &alg->nodes[i];
		if (live[i] && n->a && n->op != 'n') {
			live[n->a] = live[n->b] = true;
		}
	}
	for (i = 1; i <= root; i++) {
		if (!live[i]) {
			continue;
		}
		const MbaNode *n = &alg->nodes[i];
		MbaBitOp op = { .id = i, .a = n->a, .b = n->b, .op = n->op };
		switch (n->op) {
		case 'i':
			if (p->inputs == 2) {
				return false;
			}
			op.a = p->inputs;
			p->input[p->inputs++] = i;
			break;
		case 'n': {
			// Once all literal bit streams are stationary, a reachable
			// carry invariant can close the proof for the remaining bits.
			const ut64 change = (n->literal ^ (n->literal >> 1)) & (UT64_MAX >> 1);
			if (change) {
				p->stable = R_MAX (p->stable, 64 - r_bits_clz64 (change));
			}
			break;
		}
		case '+': case '-':
			if (p->carries >= 63) {
				return false;
			}
			op.carry = p->carries++;
			if (n->op == '-') {
				p->initial |= 1ULL << op.carry;
			}
			break;
		case '*': {
			const MbaNode *a = &alg->nodes[n->a], *b = &alg->nodes[n->b];
			if (a->op != 'n' && b->op != 'n') {
				return false;
			}
			const ut64 c = a->op == 'n'? a->literal: b->literal;
			if (c > 15 && c < UT64_MAX - 14) {
				return false;
			}
			if (p->carries > 58) {
				return false;
			}
			op.a = a->op == 'n'? n->b: n->a;
			op.scale = c <= 15? (int)c: -(int)(0 - c);
			op.carry = p->carries;
			p->carries += 5;
			p->initial |= 16ULL << op.carry;
			break;
		}
		case '&': case '|': case '^':
			break;
		default:
			return false;
		}
		p->ops[p->count++] = op;
	}
	return p->inputs == 2;
}

static const char mba_bit_candidates[] = { '+', '-', '-', '&', '|', '^' };

static unsigned mba_bit_candidates_match(const MbaAlgebra *alg, const MbaBitPlan *p, ut16 root) {
	static const ut64 tests[][2] = {
		{ 3, 5 }, { 0x129e79c481c9476aULL, 0xe3c59a46b0ef312bULL },
		{ UT64_MAX, 1 }, { 0, 0 }
	};
	unsigned possible = (1U << R_ARRAY_SIZE (mba_bit_candidates)) - 1;
	unsigned t;
	for (t = 0; t < R_ARRAY_SIZE (tests) && possible; t++) {
		ut64 values[MBA_NODES];
		int i;
		for (i = 0; i < p->count; i++) {
			const MbaBitOp *o = &p->ops[i];
			const MbaNode *n = &alg->nodes[o->id];
			if (o->op == 'i') {
				values[o->id] = tests[t][o->a];
			} else if (o->op == 'n') {
				values[o->id] = n->literal;
			} else if (!mba_eval (n->op, values[n->a], values[n->b], &values[o->id])) {
				return 0;
			}
		}
		unsigned k;
		for (k = 0; k < R_ARRAY_SIZE (mba_bit_candidates); k++) {
			if (possible & (1U << k)) {
				const bool reverse = k == 2;
				ut64 expected;
				mba_eval (mba_bit_candidates[k], tests[t][reverse], tests[t][!reverse], &expected);
				if (expected != values[root]) {
					possible &= ~(1U << k);
				}
			}
		}
	}
	return possible;
}

static bool mba_bit_prove(const MbaAlgebra *alg, const MbaBitPlan *p, ut16 root, unsigned candidate) {
	const char ref = mba_bit_candidates[candidate];
	ut64 current[MBA_BIT_STATES], next[MBA_BIT_STATES], slots[2 * MBA_BIT_STATES];
	current[0] = p->initial | (ref == '-'? 1ULL << p->carries: 0);
	unsigned count = 1, bit;
	int budget = MBA_BIT_WORK;
	for (bit = 0; bit < 64; bit++) {
		ut64 occupied[2 * MBA_BIT_STATES / 64] = {0};
		unsigned nc = 0, j;
		for (j = 0; j < count; j++) {
			const ut64 state = current[j];
			unsigned row;
			for (row = 0; row < 4; row++) {
				if ((budget -= p->count) < 0) {
					return false;
				}
				ut8 bits[MBA_NODES];
				ut64 ns = 0;
				int i;
				for (i = 0; i < p->count; i++) {
					const MbaBitOp *o = &p->ops[i];
					unsigned v;
					switch (o->op) {
					case 'i': v = (row >> o->a) & 1; break;
					case 'n': v = (alg->nodes[o->id].literal >> bit) & 1; break;
					case '&': v = bits[o->a] & bits[o->b]; break;
					case '|': v = bits[o->a] | bits[o->b]; break;
					case '^': v = bits[o->a] ^ bits[o->b]; break;
					case '+': case '-': {
						const unsigned a = bits[o->a] ^ (o->op == '-');
						const unsigned sum = a + bits[o->b] + ((state >> o->carry) & 1);
						v = sum & 1;
						ns |= (ut64)(sum >> 1) << o->carry;
						break;
					}
					default: {
						// Only small signed scalar multiplication has a
						// five-bit carry; exact division rounds downward.
						const int carry = (int)((state >> o->carry) & 31) - 16;
						const int sum = carry + o->scale * bits[o->a];
						v = (unsigned)sum & 1;
						const int c = (sum - (int)v) / 2;
						ns |= (ut64)(c + 16) << o->carry;
						break;
					}
					}
					bits[o->id] = v;
				}
				const unsigned a = row & 1, b = row >> 1;
				unsigned expected;
				if (ref == '+' || ref == '-') {
					const unsigned x = candidate == 2? b: a, y = candidate == 2? a: b;
					const unsigned sum = (x ^ (ref == '-')) + y + ((state >> p->carries) & 1);
					expected = sum & 1;
					ns |= (ut64)(sum >> 1) << p->carries;
				} else {
					expected = ref == '&'? a & b: ref == '|'? a | b: a ^ b;
				}
				if (bits[root] != expected) {
					return false;
				}
				if (bit == 63) {
					continue;
				}
				unsigned slot = (ns ^ (ns >> 32) ^ (ns >> 17)) * 2654435769U & (R_ARRAY_SIZE (slots) - 1);
				while (occupied[slot >> 6] & (1ULL << (slot & 63))) {
					if (slots[slot] == ns) {
						break;
					}
					slot = (slot + 1) & (R_ARRAY_SIZE (slots) - 1);
				}
				const ut64 flag = 1ULL << (slot & 63);
				if (!(occupied[slot >> 6] & flag)) {
					if (nc == MBA_BIT_STATES) {
						return false;
					}
					occupied[slot >> 6] |= flag;
					slots[slot] = ns;
					next[nc++] = ns;
				}
			}
		}
		if (bit >= p->stable && nc <= count) {
			// Every future transition is identical. A subset of the
			// already checked states is an exact inductive invariant.
			for (j = 0; j < nc; j++) {
				unsigned k;
				for (k = 0; k < count && current[k] != next[j]; k++) {}
				if (k == count) {
					break;
				}
			}
			if (j == nc) {
				return true;
			}
		}
		memcpy (current, next, nc * sizeof (ut64));
		count = nc;
	}
	return true;
}

static MBA_NOINLINE ut16 mba_bit_residual(MbaAlgebra *alg, ut16 root) {
	MbaBitPlan p = {0};
	if (!mba_bit_plan (alg, root, &p)) {
		return root;
	}
	unsigned candidates = mba_bit_candidates_match (alg, &p, root);
	while (candidates) {
		const unsigned k = r_bits_ctz32 (candidates);
		if (mba_bit_prove (alg, &p, root, k)) {
			const bool reverse = k == 2;
			alg->nodes[root] = (MbaNode){ .op = mba_bit_candidates[k], .a = p.input[reverse],
				.b = p.input[!reverse], .cost = 1 };
			return root;
		}
		candidates &= candidates - 1;
	}
	return root;
}

// Cheap exact root identities for the final emitted tree. The graph is
// no longer interned or mutated by another algebra pass after this point.
static ut16 mba_finish_root(MbaAlgebra *alg, ut16 id) {
	int pass;
	for (pass = 0; pass < 4 && alg->nodes[id].cost > 1; pass++) {
		MbaNode *n = &alg->nodes[id];
		const char op = n->op;
		if (!strchr ("+-&|^", op)) {
			break;
		}
		ut16 child = n->a, other = n->b;
		int side;
		bool changed = false;
		for (side = 0; side < 2; side++, child = n->b, other = n->a) {
			const MbaNode *c = &alg->nodes[child];
			if (alg->nodes[id].cost >= 3) {
				if (op == '&' && (c->op == '-' || c->op == '*') && mba_lowbit_mask (alg, other, child)) {
					id = other;
					break;
				}
				if (c->op == '&' && c->cost >= 3) {
					const char aop = alg->nodes[c->a].op, bop = alg->nodes[c->b].op;
					const ut16 x = (bop == '-' || bop == '*') && mba_lowbit_mask (alg, c->a, c->b)? c->a:
						(aop == '-' || aop == '*') && mba_lowbit_mask (alg, c->b, c->a)? c->b: 0;
					if (x) {
						n->a = side? other: x;
						n->b = side? x: other;
						changed = true;
						break;
					}
				}
			}

			if ((op == '+' || (op == '-' && side == 0)) && c->op == '-' && alg->nodes[c->b].op == 'n' && !alg->nodes[c->b].literal) {
				n->op = op == '+'? '-': '+';
				n->a = c->a;
				n->b = other;
				changed = true;
				break;
			}
			if (!c->a || (c->a != other && c->b != other)) {
				continue;
			}
			const ut16 rest = c->a == other? c->b: c->a;
			if ((op == '&' || op == '|') && c->op == op) {
				id = child;
				break;
			}
			if ((op == '&' && c->op == '|') || (op == '|' && c->op == '&')) {
				id = other;
				break;
			}
			if (op == '^' && c->op == '^') {
				id = rest;
				break;
			}
			if (op == '|' && c->op == '^') {
				n->a = rest;
				n->b = other;
				changed = true;
				break;
			}
		}
		if (side == 2) {
			const MbaNode *a = &alg->nodes[n->a], *b = &alg->nodes[n->b];
			const bool same = a->a && b->a && ((a->a == b->a && a->b == b->b)
				|| (a->a == b->b && a->b == b->a));
			const bool pair = (a->op == '&' && b->op == '|') || (a->op == '|' && b->op == '&');
			if (same && pair && (op == '+' || op == '^' || (op == '-' && a->op == '&'))) {
				n->op = op == '+'? '+': '^';
				n->a = a->a;
				n->b = a->b;
				changed = true;
			}
		}
		if (changed) {
			n->cost = R_MIN (1 + alg->nodes[n->a].cost + alg->nodes[n->b].cost, UT8_MAX);
		} else if (side == 2) {
			break;
		}
	}
	return id;
}

static RStrBuf *mba_solve(const MbaState *state, const bool *live, ut16 root, int inputs, int ops, bool temporary, const char *reg, bool join, bool masked) {
	MbaTerm terms[MBA_TERMS];
	MbaAlgebra alg;
	MbaSignatureResult signature = {0};
	mba_alg_init (&alg, terms, state->mask, state->budget, false);
	ut16 id = 0;
	// Only one machine word of truth bits. Larger supports use sparse cuts.
	if (!join && inputs <= MBA_PACKED_INPUTS && ops >= MBA_PACKED_MIN_OPS) {
		id = mba_packed (&alg, state, live, root, inputs);
	}
	ut64 need[MBA_NODES];
	if (!id && !alg.failed) {
		memset (need, 0, sizeof (need));
		mba_demand (state, need, root);
		id = mba_sparse (&alg, state, live, root, join, need,
			state->pure && !join && !state->guarded && inputs <= 5? &signature: NULL);
	}
	const bool lift = alg.boundary && alg.alternate && !join && !state->guarded;
	if (masked && !join && !state->guarded && inputs <= 4 && ops >= 3 && (!id || alg.failed || alg.nodes[id].cost > 1)) {
		MbaAlgebra trial;
		const ut16 next = mba_dag_semilinear (&trial, state, root, terms);
		if (next && !trial.failed && (!id || alg.failed || trial.nodes[next].cost < alg.nodes[id].cost)) {
			mba_select_graph (&alg, &trial, next);
			id = next;
		}
	}
	const MbaNode *tail = &state->nodes[root];
	const MbaNode *left = &state->nodes[tail->a], *right = &state->nodes[tail->b];
	const bool small_mask = tail->op == '&' && ((left->op == 'n' && r_bits_popcount64 (left->literal & state->mask) <= 8)
		|| (right->op == 'n' && r_bits_popcount64 (right->literal & state->mask) <= 8));
	if (masked && small_mask && !join && !state->guarded && ops >= 3 && (!id || alg.failed || alg.nodes[id].cost > 2)) {
		MbaAlgebra trial;
		const ut16 next = mba_finite_reduce (&trial, state, root, terms);
		if (next && !trial.failed && (!id || alg.failed || trial.nodes[next].cost < alg.nodes[id].cost)) {
			mba_select_graph (&alg, &trial, next);
			id = next;
		}
	}
	if (masked && !join && !state->guarded && ops >= 2 && (!id || alg.failed || alg.nodes[id].cost > 1)) {
		MbaAlgebra trial;
		const bool reduced = id && !alg.failed;
		const ut16 next = mba_known_reduce (&trial, reduced? alg.nodes: state->nodes, reduced? id: root, state->mask, terms, state->budget);
		if (next && !trial.failed && (!reduced || trial.nodes[next].cost < alg.nodes[id].cost)) {
			mba_select_graph (&alg, &trial, next);
			id = next;
		}
	}
	// Try a second basis only at a word/column boundary. Compare
	// against the fully reduced first result, not its intermediate form.
	if (lift && (!id || alg.failed || alg.nodes[id].cost > 1)) {
		MbaAlgebra trial;
		mba_alg_init (&trial, terms, state->mask, state->budget, true);
		const ut16 next = mba_sparse (&trial, state, live, root, false, need, NULL);
		if (next && !trial.failed && (!id || alg.failed || trial.nodes[next].cost < alg.nodes[id].cost)) {
			mba_select_graph (&alg, &trial, next);
			id = next;
		}
	}
	if (id && !alg.failed && state->pure && !join && !state->guarded && !state->zero_extend && state->bits == 64
			&& root >= 48 && ops >= 16 && alg.nodes[id].cost >= 8 && alg.nodes[id].cost + 4 <= ops) {
		id = mba_refine (&alg, id, state->budget, false);
	}
	if (id && !alg.failed && state->pure && !join && !state->guarded && !state->zero_extend && state->bits == 64
			&& inputs <= 3 && ops >= 4 && alg.nodes[id].cost >= 3 && mba_recover_uniform (alg.nodes, alg.mask, id)) {
		id = mba_refine (&alg, id, state->budget, true);
	}
	// If no previous solver reduced the input, the original graph may
	// still expose shared coordinates not present in an emitted candidate.
	if (state->pure && !join && !state->guarded && !state->zero_extend && state->bits == 64
			&& inputs <= 2 && ops >= 5 && (!id || alg.failed || alg.nodes[id].cost >= ops)
			&& mba_recover_uniform (state->nodes, state->mask, root)) {
		MbaAlgebra trial;
		memset (need, 0, sizeof (need));
		mba_demand (state, need, root);
		mba_alg_init (&trial, terms, state->mask, state->budget, true);
		const ut16 next = mba_sparse_recover (&trial, state, live, root, need);
		if (next && !trial.failed && (!id || alg.failed || trial.nodes[next].cost < alg.nodes[id].cost)) {
			mba_select_graph (&alg, &trial, next);
			id = next;
		}
	}
	if (!id || alg.failed) {
		free (signature.nodes);
		return NULL;
	}
	if (state->pure && !join && !state->guarded && !state->zero_extend && state->bits == 64
			&& inputs <= 2 && ops >= 6 && alg.nodes[id].cost >= 3 && mba_recover_uniform (alg.nodes, alg.mask, id)) {
		id = mba_canonical_refine (&alg, id, state->budget);
	}
	id = mba_finish_root (&alg, id);
	if (state->pure && !join && !state->guarded && !state->zero_extend && state->bits == 64
			&& inputs == 2 && ops >= 6 && alg.nodes[id].cost > 1) {
		id = mba_bit_residual (&alg, id);
	}
	if (signature.nodes) {
		const ut16 sig = signature.root;
		if (signature.nodes[sig].cost < alg.nodes[id].cost) {
			memcpy (alg.nodes, signature.nodes, (sig + 1) * sizeof (MbaNode));
			alg.nnodes = sig + 1;
			id = sig;
		}
		free (signature.nodes);
	}
	const bool extend = state->zero_extend && alg.nodes[id].op != 'n';
	// A removed guard pays for at most one terminal zero extension.
	const int cost = alg.nodes[id].cost + (extend && !state->guarded);
	if (cost > ops || (cost == ops && !temporary && !state->guarded)) {
		return NULL;
	}
	// A raw constant can still have high bits before a terminal low-word copy.
	// Otherwise avoid trading shifts for multiplies to inline temporaries.
	const bool direct = !join && cost == ops && !state->zero_extend && state->nodes[root].cost == ops;
	RStrBuf *out = r_strbuf_new (NULL);
	if (out && mba_emit (direct? state->nodes: alg.nodes, direct? root: id, out, reg, extend)) {
		return out;
	}
	r_strbuf_free (out);
	return NULL;
}

// Lower the calculation to 32 bits only when the final full-width assignment
// explicitly copies the low alias into the requested wide register.
static bool mba_final_low_alias(MbaState *state, const RRegItem *target, const char *expr, size_t n, const char *reg, size_t rn, bool *terminal_signext) {
	if (target->size != 64 || !state->low_alias) {
		return false;
	}
	if (n <= rn + 4 || expr[n - 1] != '=' || expr[n - 2] != ',' || expr[n - rn - 3] != ',') {
		return false;
	}
	const char *end = expr + n - rn - 3, *start = end;
	const char last = end[-1];
	// Reject arithmetic suffixes before comparing the destination name
	// or looking up a register. Only the sign-extension terminal can
	// request the bounded constant proof.
	if (last == '~') {
		*terminal_signext = n <= 512 && end - expr >= 2 && end[-2] == ','
			&& !memcmp (expr + n - rn - 2, reg, rn);
		return false;
	}
	if (!((last >= 'a' && last <= 'z') || (last >= '0' && last <= '9') || last == '_'
			|| (last >= 'A' && last <= 'Z')) || memcmp (expr + n - rn - 2, reg, rn)) {
		return false;
	}
	while (start > expr && start[-1] != ',') {
		start--;
	}
	const size_t len = end - start;
	if (!len || len >= MBA_REG_NAME || *start < 'a' || *start > 'z') {
		return false;
	}
	const RRegItem *low = mba_profile_reg (state->gprs, r_strs_new (start, end));
	return low && low->type == R_REG_TYPE_GPR && low->arena == target->arena
		&& low->size == 32 && low->offset == target->offset;
}

// Definitions precede their consumers. Mark just the target's dependency cone,
// then evaluate forms in definition order; dead inputs consume no terms.
static RStrBuf *mba_slice(MbaState *state, ut16 root, const char *reg) {
	if (!root) {
		return NULL;
	}
	// A folded explicit operation already proves the complete target word.
	// Do not send a constant cone back through the general algebra solver.
	if (R_UNLIKELY (state->nodes[root].op == 'n' && !state->guarded && !state->memory
			&& (state->trace_known || (!state->opaque && state->nodes[root].a
				&& !(state->writes[root] & MBA_IMPLICIT))))) {
		return r_strbuf_newf ("0x%" PFMT64x ",%s,=", state->nodes[root].literal & state->mask, reg);
	}
	bool live[MBA_NODES] = {0};
	int i, ops = 0, inputs = 0;
	int path_ops[MBA_PATHS] = {0};
	int path = state->npaths - 1;
	const bool single = path == 0;
	bool temporary = false, masked = false;
	live[root] = true;
	for (i = root; i > 0; i--) {
		if (live[i]) {
			const MbaNode *n = &state->nodes[i];
			inputs += n->op == 'i';
			if (n->a) {
				live[n->a] = true;
				live[n->b] = true;
				if (n->op == '&' || n->op == '|' || n->op == '^') {
					const MbaNode *a = &state->nodes[n->a], *b = &state->nodes[n->b];
					masked |= (a->op == 'n' && (a->literal & state->mask) && (a->literal & state->mask) != state->mask)
						|| (b->op == 'n' && (b->literal & state->mask) && (b->literal & state->mask) != state->mask);
				}
				temporary |= i != root && (state->writes[i] & MBA_TEMPORARY);
				if (single) {
					ops += !(state->writes[i] & MBA_IMPLICIT);
				} else {
					while (path > 0 && i < state->ends[path - 1]) {
						path--;
					}
					if (i < state->ends[state->npaths - 1] && !(state->writes[i] & MBA_IMPLICIT)) {
						path_ops[path]++;
					}
				}
			}
		}
	}
	// Only leaf nodes are shared. Do not charge the proof or sum both arms.
	if (!single) {
		for (i = 0; i < state->npaths; i++) {
			ops = R_MAX (ops, path_ops[i]);
		}
	}
	RStrBuf *out = NULL;
	if (ops >= 2 || state->guarded) {
		out = mba_solve (state, live, root, inputs, ops, temporary && !state->stack_order, reg, state->npaths > 1, masked);
	}
	if (state->npaths > 1 && !out) {
		ut64 constant = 0;
		ut16 id = 0;
		if (mba_guarded_choice (state, ops, &constant, &id)) {
			if (!id) {
				return r_strbuf_newf ("0x%" PFMT64x ",%s,=", constant, reg);
			}
		} else {
			id = mba_guarded_congruence (state, ops);
		}
		if (id) {
			// The path is now known to be valid for every input. Normalize
			// only that expression, not the synthetic proof root.
			bool chosen[MBA_NODES] = {0};
			chosen[id] = true;
			int nin = 0;
			for (i = id; i > 0; i--) {
				if (chosen[i]) {
					const MbaNode *n = &state->nodes[i];
					nin += n->op == 'i';
					if (n->a) {
						chosen[n->a] = chosen[n->b] = true;
					}
				}
			}
			out = mba_solve (state, chosen, id, nin, ops, true, reg, false, false);
			if (out) {
				return out;
			}
			out = r_strbuf_new (NULL);
			if (out && mba_emit (state->nodes, id, out, reg, false)) {
				return out;
			}
			r_strbuf_free (out);
			return NULL;
		}
	}
	return out;
}

typedef struct {
	union {
		ut64 alternatives;
		ut64 literal;
	};
	ut16 value;
	ut8 reg; // One-based profile cache index, zero for computed values.
	bool constant;
	ut8 inverted;
} MbaOperand;

static ut64 mba_source(MbaOperand op) {
	return op.reg? 1ULL << (op.reg - 1): op.constant? 0: op.alternatives;
}

static MbaReg *mba_word_reg(MbaState *state, ut8 index) {
	return &state->regs[state->regs[index - 1].word];
}

static ut16 operand_value(MbaState *state, MbaOperand op) {
	return op.reg? mba_read (state, mba_word_reg (state, op.reg)): op.value;
}

// Only a full-width expression can prove that the entire ESIL guard is zero.
static MBA_NOINLINE bool mba_guard_prove(MbaState *state, ut16 id, ut64 *value) {
	state->budget -= id;
	const MbaNode *n = &state->nodes[id];
	const MbaNode *a = &state->nodes[n->a], *b = &state->nodes[n->b];
	// A local identity proves zero even when the common operand is a
	// complex word. Avoid constructing an algebra for the same value twice.
	if (n->a == n->b && (n->op == '^' || n->op == '-')) {
		*value = 0;
		return true;
	}
	// For a full-width symbolic input and a literal, variability (or an
	// annihilator) follows directly from modular word semantics.
	if ((a->op == 'i' && b->op == 'n') || (a->op == 'n' && b->op == 'i')) {
		const ut64 c = a->op == 'n'? a->literal: b->literal;
		switch (n->op) {
		case '+': case '-': case '^':
			return false;
		case '&': case '*':
			if (!c) {
				*value = 0;
				return true;
			}
			return false;
		case '|':
			if (c == UT64_MAX) {
				*value = UT64_MAX;
				return true;
			}
			return false;
		case '<': case '>':
			if ((a->op == 'n' && c >= 64) || (b->op == 'n' && !c)) {
				*value = 0;
				return true;
			}
			return false;
		}
	}
	// Distinct free words admit two assignments with different results.
	// Equal inputs are also variable for these operators (e.g. x+x).
	if (a->op == 'i' && b->op == 'i' && (n->op == '+' || n->op == '-' || n->op == '*'
			|| n->op == '&' || n->op == '|' || n->op == '^')) {
		return false;
	}
	ut64 need[MBA_NODES] = {0};
	mba_demand (state, need, id);
	const MbaResidue residue = mba_residue (state, need, id, &state->budget, value);
	if (residue != MBA_RESIDUE_UNKNOWN) {
		// Two different exact results rule out a constant. No symbolic
		// algebra pass can prove the contrary.
		return residue == MBA_RESIDUE_CONSTANT;
	}
	if (!state->nodes[id].a || state->budget < id) {
		return false;
	}
	// A full-width uniform identity (e.g. x ^ x) can prove a guard
	// without enumerating any of the input word's 64 individual bits.
	bool live[MBA_NODES] = {0};
	live[id] = true;
	int i;
	for (i = id; i > 0; i--) {
		if (live[i] && state->nodes[i].a) {
			live[state->nodes[i].a] = true;
			live[state->nodes[i].b] = true;
		}
	}
	MbaTerm terms[MBA_TERMS];
	const int budget = state->budget - id;
	MbaAlgebra alg;
	mba_alg_init (&alg, terms, state->mask, budget, false);
	const ut16 best = mba_sparse (&alg, state, live, id, false, need, NULL);
	state->budget -= id + budget - R_MAX (0, alg.budget);
	if (best && !alg.failed && alg.nodes[best].op == 'n') {
		*value = alg.nodes[best].literal;
		return true;
	}
	return false;
}
static inline FUNC_ATTR_ALWAYS_INLINE bool mba_guard(MbaState *state, MbaOperand guard, ut64 *value) {
	if (guard.constant) {
		*value = state->nodes[guard.value].literal;
		return true;
	}
	// An unresolved register is a free input. Do not consult the current arena.
	const ut16 id = guard.reg? mba_word_reg (state, guard.reg)->value: guard.value;
	if (!id || state->bits != 64 || state->budget < id) {
		return false;
	}
	if (state->nodes[id].op == 'n') {
		*value = state->nodes[id].literal;
		return true;
	}
	if (state->nodes[id].op == 'i') {
		return false;
	}
	return mba_guard_prove (state, id, value);
}

typedef struct {
	ut64 sources;
	bool skip;
	bool joined;
	bool seen_else;
	bool conditional;
	ut8 outputs;
	ut8 tested;
	bool inverted;
	ut16 start;
} MbaScope;

static inline bool mba_flag_index(char ch) {
	return ch == 'c' || ch == 'b' || ch == 'o' || ch == 's';
}

static inline int mba_steps(const MbaState *state) {
	return state->nsteps + state->trace_cap - state->trace_limit;
}

// Fuse stack-neutral weak writes at depth zero. Longer names and values
// still go through the regular parser.
static inline const char *mba_weak(MbaState *state, const char *p, const char *end, bool dag) {
	while (end - p >= 7 && state->nsteps + 4 <= state->trace_limit) {
		const char *start = p;
		bool flag = *p == '$';
		const char *dst;
		int count = 3;
		if (flag) {
			if ((p[1] != 'z' && p[1] != 'p') || p[2] != ',') {
				break;
			}
			dst = p + 3;
		} else if (*p >= '0' && *p <= '9') {
			const char *q = p + 1 + (p[1] >= '0' && p[1] <= '9');
			if (*q != ',') {
				break;
			}
			dst = q + 1;
			if (*dst == '$' && dst[2] == ',' && mba_flag_index (dst[1])) {
				flag = true;
				dst += 3;
				count++;
			}
		} else {
			break;
		}
		if (end - dst < 5 || memcmp (dst + 2, ",:=", 3) || (dst[5] && dst[5] != ',')) {
			break;
		}
		MbaReg *slot = mba_reg (state, r_strs_new (dst, dst + 2));
		if (!slot || slot->item->offset < 0 || (dag && mba_word (state, slot->item))) {
			break;
		}
		MbaStep *step = &state->trace[state->nsteps++];
		*step = (MbaStep){ .token = start, .length = dst + 5 - start, .dst = slot - state->regs,
			.effect = flag? MBA_WEAK_FLAG: MBA_WEAK };
		if (dag) {
			mba_write (state, slot, 0, false);
		}
		state->trace_limit -= count - 1;
		p = dst + 5 + (dst[5] == ',');
	}
	return p;
}

static inline bool mba_width(char c, bool update) {
	return c == '1' || c == '2' || c == '4' || c == '8' || (c == '3' && !update);
}

typedef enum { MBA_DAG, MBA_JOIN, MBA_TRACE, MBA_TRACE_CONST } MbaMode;

static MbaOperand mba_immediate(MbaState *state, MbaMode mode, ut64 literal) {
	if (mode == MBA_DAG) {
		ut16 id = mba_literal (state, literal);
		return (MbaOperand){ .value = id, .constant = id != 0 };
	}
	return (MbaOperand){ .literal = literal, .constant = true };
}

// The ESIL subset rejects integer suffixes and admits only -1 or
// unsigned digits. Accumulate modulo the word size, as r_strs_tonum does.
static inline bool mba_parse_number(RStrs token, ut64 *value) {
	const ut8 *p = (const ut8 *)token.a, *end = (const ut8 *)token.b;
	if (*p == '-') {
		*value = UT64_MAX;
		return end - p == 2 && p[1] == '1';
	}
	ut64 v = 0;
	if (end - p > 1 && p[0] == '0' && p[1] == 'x') {
		p += 2;
		if (p == end) {
			return false;
		}
		// Decode and validate a nibble in one lookup. Zero is invalid;
		// the biased table accepts upper and lower case.
		static const ut8 hex[256] = {
			['0'] = 1, ['1'] = 2, ['2'] = 3, ['3'] = 4, ['4'] = 5,
			['5'] = 6, ['6'] = 7, ['7'] = 8, ['8'] = 9, ['9'] = 10,
			['a'] = 11, ['b'] = 12, ['c'] = 13, ['d'] = 14, ['e'] = 15, ['f'] = 16,
			['A'] = 11, ['B'] = 12, ['C'] = 13, ['D'] = 14, ['E'] = 15, ['F'] = 16
		};
		while (p < end) {
			const unsigned digit = hex[*p++];
			if (!digit) {
				return false;
			}
			v = (v << 4) | (digit - 1);
		}
	} else {
		while (p < end) {
			const unsigned digit = *p++ - '0';
			if (digit > 9) {
				return false;
			}
			v = v * 10 + digit;
		}
	}
	*value = v;
	return true;
}

// Most ESIL tokens are one to three bytes. Bypass the delimiter loop
// for them and use the library's vector scan for long names/literals.
static inline const char *mba_token_end(const char *start, const char *end) {
	const size_t left = end - start;
	if (*start == ',') {
		return start;
	}
	if (left > 1 && start[1] == ',') {
		return start + 1;
	}
	if (left > 2 && start[2] == ',') {
		return start + 2;
	}
	if (left > 3 && start[3] == ',') {
		return start + 3;
	}
	const char *comma = strchr (start, ',');
	return comma? comma: end;
}

// Exact register constants form a sparse, consumption-time environment on
// the straight-line trace. No algebraic DAG is built for a constant result.
static MBA_NOINLINE MbaOperand mba_trace_alias_constant(const MbaState *state, const ut64 *values, ut64 known, const MbaReg *reg) {
	const RRegItem *item = reg->item;
	if (item->offset % 8 == 0 && item->size % 8 == 0) {
		ut64 candidates = known & reg->overlaps;
		while (candidates) {
			const unsigned i = r_bits_ctz64 (candidates);
			candidates &= candidates - 1;
			const RRegItem *src = state->regs[i].item;
			if (src->offset % 8 == 0 && src->offset <= item->offset
					&& (ut64)item->offset + item->size <= (ut64)src->offset + src->size) {
				return (MbaOperand){ .constant = true, .literal = (values[i] >> (item->offset - src->offset)) & r_num_bitmask (item->size) };
			}
		}
	}
	return (MbaOperand){0};
}

static inline FUNC_ATTR_ALWAYS_INLINE MbaOperand mba_trace_constant(const MbaState *state, const ut64 *values, ut64 known, MbaOperand a) {
	if (!a.reg) {
		return a;
	}
	// Profile constants have already been materialized by the trace parser.
	const unsigned i = a.reg - 1;
	if (known & (1ULL << i)) {
		return (MbaOperand){ .constant = true, .literal = values[i] };
	}
	const MbaReg *reg = &state->regs[i];
	if (state->low_alias && (known & reg->overlaps)) {
		return mba_trace_alias_constant (state, values, known, reg);
	}
	return (MbaOperand){0};
}

static inline FUNC_ATTR_ALWAYS_INLINE bool mba_trace_binary(char op, MbaOperand a, MbaOperand b, MbaOperand *result) {
	*result = (MbaOperand){0};
	if (op == '~') {
		if (a.constant && !a.literal) {
			result->constant = true;
		} else if (a.constant && b.constant) {
			const ut64 width = a.literal;
			result->constant = true;
			if (width >= 64) {
				result->literal = b.literal;
			} else {
				const ut64 sign = 1ULL << (width - 1);
				result->literal = ((b.literal & r_num_bitmask (width)) ^ sign) - sign;
			}
		}
		return true;
	}
	if (a.constant && b.constant) {
		result->constant = mba_eval (op, a.literal, b.literal, &result->literal);
		return result->constant;
	} else if ((op == '*' || op == '&') && ((a.constant && !a.literal) || (b.constant && !b.literal))) {
		result->constant = true;
	}
	return true;
}

// Prove just the bits observed by a sign extension. A bounded backward
// transfer follows only demanded operands; unknown input bits are never
// assigned arbitrary test values.
static bool mba_dag_bits_constant(const MbaState *state, ut16 id, ut64 need, ut64 *value, int *budget, int depth) {
	if (!need) {
		*value = 0;
		return true;
	}
	if (!id || *budget <= 0 || depth == MBA_STACK) {
		return false;
	}
	(*budget)--;
	const MbaNode *n = &state->nodes[id];
	if (n->op == 'n') {
		*value = n->literal & need;
		return true;
	}
	if (n->op == 'i' || !n->a || !n->b) {
		return false;
	}
	const MbaNode *x = &state->nodes[n->a], *y = &state->nodes[n->b];
	// A constant mask transfers demand directly to the nonliteral side.
	if ((n->op == '&' || n->op == '|' || n->op == '^') && (x->op == 'n' || y->op == 'n')) {
		const bool first = x->op == 'n';
		const ut64 literal = first? x->literal: y->literal;
		const ut16 child = first? n->b: n->a;
		if (n->op == '&') {
			return mba_dag_bits_constant (state, child, need & literal, value, budget, depth + 1);
		}
		const ut64 wanted = n->op == '|'? need & ~literal: need;
		if (!mba_dag_bits_constant (state, child, wanted, value, budget, depth + 1)) {
			return false;
		}
		*value = (n->op == '|'? *value | literal: *value ^ literal) & need;
		return true;
	}
	if ((n->op == '<' || n->op == '>') && x->op == 'n') {
		const ut64 shift = x->literal;
		if (shift >= 64) {
			*value = 0;
			return true;
		}
		const ut64 wanted = n->op == '<'? need >> shift: need << shift;
		if (!mba_dag_bits_constant (state, n->b, wanted, value, budget, depth + 1)) {
			return false;
		}
		*value = (n->op == '<'? *value << shift: *value >> shift) & need;
		return true;
	}
	ut64 aneed = need, bneed = need;
	switch (n->op) {
	case '&':
		if (x->op == 'n') {
			bneed &= x->literal;
		}
		if (y->op == 'n') {
			aneed &= y->literal;
		}
		break;
	case '|':
		if (x->op == 'n') {
			bneed &= ~x->literal;
		}
		if (y->op == 'n') {
			aneed &= ~y->literal;
		}
		break;
	case '^':
		if (n->a == n->b) {
			*value = 0;
			return true;
		}
		break;
	case '+': case '-': case '*':
		aneed = bneed = UT64_MAX >> r_bits_clz64 (need);
		if (n->op == '*' && ((x->op == 'n' && !x->literal) || (y->op == 'n' && !y->literal))) {
			*value = 0;
			return true;
		}
		break;
	case '<': case '>':
		if (x->op != 'n') {
			return false;
		}
		aneed = UT64_MAX;
		bneed = x->literal >= 64? 0: n->op == '<'? need >> x->literal: need << x->literal;
		break;
	default:
		return false;
	}
	ut64 a, b;
	// For AND/OR, a literal is needed at its actual value even if the
	// opposite operand fixes some output bits.
	if (x->op == 'n') {
		a = x->literal;
	} else if (!mba_dag_bits_constant (state, n->a, aneed, &a, budget, depth + 1)) {
		return false;
	}
	if (y->op == 'n') {
		b = y->literal;
	} else if (!mba_dag_bits_constant (state, n->b, bneed, &b, budget, depth + 1)) {
		return false;
	}
	if (!mba_eval (n->op, a, b, value)) {
		return false;
	}
	*value &= need;
	return true;
}

// A proof reads a view of a definition without creating a new DAG node.
// Only the bits covered by a little-endian containing write are available.
typedef struct {
	ut16 id;
	ut8 shift, size, available;
} MbaBitView;

static MBA_NOINLINE MbaBitView mba_dag_alias_view(const MbaState *state, const MbaReg *reg, const RRegItem *item) {
	ut64 overlap = reg->overlaps;
	while (overlap) {
		const MbaReg *other = &state->regs[r_bits_ctz64 (overlap)];
		overlap &= overlap - 1;
		const RRegItem *src = other->item;
		if (!other->written || !other->value || src->offset < 0 || item->offset < src->offset
				|| src->offset % 8 || item->offset % 8 || item->size % 8) {
			continue;
		}
		const unsigned shift = item->offset - src->offset;
		const unsigned span = R_MIN (src->size, state->bits);
		if (shift < span && (ut64)item->offset + item->size <= (ut64)src->offset + src->size) {
			return (MbaBitView){ other->value, shift, item->size, R_MIN (item->size, span - shift) };
		}
	}
	return (MbaBitView){0};
}

static inline FUNC_ATTR_ALWAYS_INLINE MbaBitView mba_dag_view(const MbaState *state, MbaOperand op) {
	if (!op.reg) {
		return (MbaBitView){ op.value, 0, 64, 64 };
	}
	const MbaReg *slot = &state->regs[op.reg - 1];
	const MbaReg *reg = &state->regs[slot->word];
	const RRegItem *item = slot->item;
	if (reg->value) {
		return (MbaBitView){ reg->value, 0, item->size, R_MIN (item->size, state->bits) };
	}
	if (state->low_alias && reg->overlaps && mba_word (state, item)) {
		return mba_dag_alias_view (state, reg, item);
	}
	return (MbaBitView){0};
}

static MBA_COLD MbaOperand mba_dag_signext_prove(MbaState *state, MbaBitView count, MbaBitView src, ut64 w) {
	const ut64 mask = r_num_bitmask (R_MIN (w, (ut64)state->bits));
	const ut64 observed = mask & r_num_bitmask (src.size);
	if (observed & ~r_num_bitmask (src.available)) {
		return (MbaOperand){0};
	}
	ut64 v = 0;
	if (observed) {
		const MbaNode *n = &state->nodes[src.id];
		if (n->op == 'n') {
			v = (n->literal >> src.shift) & observed;
		} else {
			if (n->op == 'i') {
				return (MbaOperand){0};
			}
			int budget = R_MIN (24, state->budget);
			const int initial = budget;
			const bool proved = mba_dag_bits_constant (state, src.id, observed << src.shift, &v, &budget, 0);
			state->budget -= initial - budget;
			if (!proved) {
				return (MbaOperand){0};
			}
			v = (v >> src.shift) & observed;
		}
	}
	ut64 result = v;
	if (w && w < 64) {
		const ut64 sign = 1ULL << (w - 1);
		result = (v ^ sign) - sign;
	}
	const ut16 id = src.id? mba_node (state, (MbaNode){ .op = 'n', .a = count.id, .b = src.id, .literal = result })
		: mba_literal (state, result);
	state->trace_known |= id != 0;
	return (MbaOperand){ .value = id, .constant = id && (state->bits == 64 || w <= 32) };
}

static MBA_COLD MbaOperand mba_dag_signext(MbaState *state, MbaOperand a, MbaOperand b) {
	if (state->bits != 64 && !a.constant) {
		return (MbaOperand){0};
	}
	const MbaBitView count = mba_dag_view (state, a);
	if (!count.id || count.available < count.size || state->nodes[count.id].op != 'n') {
		return (MbaOperand){0};
	}
	const ut64 w = (state->nodes[count.id].literal >> count.shift) & r_num_bitmask (count.size);
	if (!w && b.reg && mba_word (state, state->regs[b.reg - 1].item)) {
		const ut16 id = mba_literal (state, 0);
		state->trace_known |= id != 0;
		return (MbaOperand){ .value = id, .constant = id != 0 };
	}
	const MbaBitView src = mba_dag_view (state, b);
	if (!src.id || (w && state->nodes[src.id].op == 'i')) {
		return (MbaOperand){0};
	}
	return mba_dag_signext_prove (state, count, src, w);
}

static inline bool mba_arithmetic(char c) {
	return c == '+' || c == '-' || c == '*' || c == '&' || c == '|' || c == '^';
}

static inline void mba_preserve(const MbaState *state, MbaStep *step, const MbaReg *dst, MbaOperand a) {
	const RRegItem *src = a.reg? state->regs[a.reg - 1].item: NULL;
	// Copying a low alias into its parent changes only the high bits.
	if (src && state->low_alias && src->offset == dst->item->offset
			&& src->size < dst->item->size
			&& mba_word (state, src) && mba_word (state, dst->item)) {
		step->preserved = src->size;
	}
}

// Decode an immediate and its register consumer once. A relative value
// reads the base now, not when the result is popped. An update is stack-neutral.
static inline const char *mba_immediate_reg(MbaState *state, MbaStep *step, const char *p, const char *end, MbaOperand *out, ut64 literal, bool dag) {
	const char *q = mba_token_end (p, end);
	if (end - q < 2) {
		return NULL;
	}
	const char op = q[1];
	const bool update = q[2] == '=';
	if (update? !mba_arithmetic (op): op != '+' && op != '-') {
		return NULL;
	}
	const char *next = q + 2 + update;
	if (*next && *next != ',') {
		return NULL;
	}
	MbaReg *base = mba_reg (state, r_strs_new (p, q));
	if (!base || base->item->offset < 0) {
		return NULL;
	}
	step->length += next - p + 1;
	state->trace_limit -= 2;
	ut16 value = 0;
	if (dag) {
		const ut16 a = mba_literal (state, literal);
		const ut16 b = mba_read (state, &state->regs[base->word]);
		value = mba_op (state, op, a, b);
	}
	if (update) {
		step->effect = MBA_UPDATE;
		step->dst = base - state->regs;
		step->reads = 1ULL << step->dst;
		if (dag) {
			mba_write (state, &state->regs[base->word], value, false);
		}
	} else {
		step->effect = MBA_RELATIVE;
		step->reg = base - state->regs + 1;
		step->offset = op == '+'? literal: 0 - literal;
		*out = (MbaOperand){ .value = value };
	}
	return next + (*next == ',');
}

// A skipped arm changes nesting but not the operand stack. Each unknown
// branch site has one bit of the bounded replay mask.
static inline FUNC_ATTR_ALWAYS_INLINE ut16 mba_path(MbaState *state, MbaReg *target, const char *expr, const char *end, unsigned choices, MbaMode mode) {
	const bool project = mode != MBA_DAG;
	const bool linear = mode == MBA_TRACE || mode == MBA_TRACE_CONST;
	const bool exact = mode == MBA_TRACE_CONST;
	ut64 values[MBA_REGS] = {0}, known = 0;
	MbaOperand stack[MBA_STACK];
	state->trace_limit = state->trace_cap;
	int depth = 0, level = 0, last_write = 0;
	MbaScope scopes[MBA_STACK + 1];
	scopes[0] = (MbaScope){0};
	// As in r_esil_parse, most tokens are only one to three bytes.
	const char *p = expr;
	while (*p && !state->incomplete) {
		if (!depth && !scopes[level].skip && (*p == '$' || (*p >= '0' && *p <= '9'))) {
			const int first = state->nsteps;
			const char *next = mba_weak (state, p, end, !project);
			if (exact && known) {
				int j;
				for (j = first; j < state->nsteps; j++) {
					const unsigned dst = state->trace[j].dst;
					known &= ~(state->regs[dst].overlaps | (1ULL << dst));
				}
			}
			if (mode == MBA_JOIN && next != p) {
				last_write = state->nsteps;
			}
			p = next;
			if (!*p) {
				break;
			}
		}
		const char *start = p;
		p = mba_token_end (start, end);
		if (p == start || p - start >= ST32_MAX) {
			return 0;
		}
		const RStrs token = r_strs_new (start, p);
		const size_t len = p - start;
		const char ch = *start;
		if (*p) {
			p++;
		}
		if (ch == '?' && r_strs_equals_str (token, "?{")) {
			if (level == MBA_STACK) {
				return 0;
			}
			state->guarded = true;
			// Join unknown tests in the trace itself. A literal test still
			// removes its untaken arm without consuming a join slot.
			if (mode == MBA_JOIN || (linear && !scopes[level].skip && depth && !stack[depth - 1].constant)) {
				if (depth != 1 || state->nsteps == state->trace_limit) {
					return 0;
				}
				const MbaOperand guard = stack[--depth];
				const ut64 reads = mba_source (guard);
				state->trace[state->nsteps++] = (MbaStep){ .effect = MBA_IF, .token = start, .length = len, .reads = reads };
				// Only an immediate register test or its logical negation
				// establishes a nonzero divisor on the corresponding arm.
				const bool inverted = guard.inverted && state->nsteps >= 2
					&& *state->trace[state->nsteps - 2].token == '!';
				scopes[++level] = (MbaScope){ .start = state->nsteps, .conditional = true, .joined = true,
					.tested = inverted? guard.inverted: guard.reg, .inverted = inverted };
				continue;
			}
			bool skip = scopes[level].skip;
			bool conditional = false;
			if (!skip) {
				if (!depth) {
					return 0;
				}
				ut64 value;
				const MbaOperand guard = stack[--depth];
				if (state->nsteps == state->trace_limit) {
					return 0;
				}
				MbaStep *step = &state->trace[state->nsteps++];
				if (linear) {
					*step = (MbaStep){ .effect = MBA_POP };
					skip = !guard.literal;
				} else if (mba_guard (state, guard, &value)) {
					// A later constant may depend on a particular earlier arm.
					state->partial |= state->nguards != 0;
					*step = (MbaStep){ .effect = MBA_POP };
					skip = !value;
				} else {
					conditional = true;
					state->partial |= depth != 0;
					*step = (MbaStep){ .effect = MBA_IF, .token = start, .length = len, .reads = mba_source (guard) };
					int branch;
					for (branch = 0; branch < state->nguards; branch++) {
						if (state->guards[branch] == token.a) {
							break;
						}
					}
					if (branch == MBA_BRANCH_BITS) {
						return 0;
					}
					if (branch == state->nguards) {
						state->guards[state->nguards++] = token.a;
					}
					state->decisions |= 1U << branch;
					if (state->bits == 64) {
						state->predicates[state->npaths][branch] = operand_value (state, guard);
					}
					skip = choices & (1U << branch);
				}
			}
			const bool joined = scopes[level].joined;
			scopes[++level] = (MbaScope){ .skip = skip, .conditional = conditional, .joined = joined };
			continue;
		}
		if (ch == '}') {
			if (!level) {
				return 0;
			}
			if (project && scopes[level].conditional) {
				MbaScope *scope = &scopes[level];
				if (state->nsteps == state->trace_limit || depth > 1) {
					return 0;
				}
				if (len == 1 && depth == scope->outputs) {
					// A stack select may defer either register read until after the join.
					if (depth) {
						const ut64 sources = scope->sources | mba_source (stack[0]);
						stack[0] = (MbaOperand){ .alternatives = sources };
					}
					state->trace[state->nsteps++] = (MbaStep){ .effect = MBA_END, .token = start, .length = len };
					level--;
				} else if (!scope->seen_else && r_strs_equals_str (token, "}{")) {
					scope->seen_else = true;
					scope->start = state->nsteps;
					scope->outputs = depth;
					scope->sources = depth? mba_source (stack[0]): 0;
					depth = 0;
					state->trace[state->nsteps++] = (MbaStep){ .effect = MBA_ELSE, .token = start, .length = len };
				} else {
					return 0;
				}
				continue;
			}
			if (len == 1) {
				if (scopes[level].conditional) {
					if (state->nsteps == state->trace_limit) {
						return 0;
					}
					state->partial |= depth != 0;
					state->trace[state->nsteps++] = (MbaStep){ .effect = MBA_END, .token = start, .length = len };
				}
				level--;
			} else if (r_strs_equals_str (token, "}{") && !scopes[level].seen_else) {
				state->partial |= scopes[level].conditional;
				// A memory trace with a skipped arm must be joined, not replayed.
				if (!project && state->partial && state->memory) {
					return 0;
				}
				scopes[level].seen_else = true;
				scopes[level].skip = scopes[level - 1].skip || !scopes[level].skip;
			} else {
				return 0;
			}
			continue;
		}
		if (scopes[level].skip) {
			continue;
		}
		if (state->nsteps == state->trace_limit) {
			return 0;
		}
		MbaStep *step = &state->trace[state->nsteps++];
		*step = (MbaStep){ .token = start, .length = len };
		if (ch >= 'a' && ch <= 'z') {
			MbaReg *slot = mba_reg (state, token);
			if (!slot || depth == MBA_STACK) {
				return 0;
			}
			// Consume an adjacent destination in place. Keep the original
			// operand depth and token limits, including for nested writes.
			if (!exact && depth && *p == '=' && (!p[1] || p[1] == ',')
					&& state->nsteps < state->trace_limit && slot->item->offset >= 0) {
				const MbaOperand src = stack[--depth];
				step->effect = MBA_BIND;
				step->dst = slot - state->regs;
				step->reads = mba_source (src);
				step->length += 2;
				state->trace_limit--;
				mba_preserve (state, step, slot, src);
				if (!project) {
					mba_write (state, &state->regs[slot->word], operand_value (state, src), !src.reg);
				} else if (mode == MBA_JOIN) {
					last_write = state->nsteps;
				}
				p += 1 + (p[1] == ',');
				continue;
			}
			step->reg = slot - state->regs + 1;
			if (slot->item->offset < 0) {
				// Profile ?0 and ?1 read as constants, not writable aliases.
				stack[depth++] = mba_immediate (state, mode, slot->item->offset == -1? 0: UT64_MAX);
			} else {
				stack[depth++] = (MbaOperand){ .reg = step->reg };
			}
			continue;
		}
		if ((ch >= '0' && ch <= '9') || (ch == '-' && len == 2 && start[1] == '1')) {
			ut64 literal;
			if (depth == MBA_STACK || !mba_parse_number (token, &literal)) {
				return 0;
			}
			if (!exact && *p >= 'a' && *p <= 'z' && depth <= MBA_STACK - 2
					&& state->nsteps + 2 <= state->trace_limit) {
				const char *next = mba_immediate_reg (state, step, p, end, &stack[depth], literal, !project);
				if (next) {
					if (step->effect == MBA_RELATIVE) {
						depth++;
					} else if (mode == MBA_JOIN) {
						last_write = state->nsteps;
					}
					p = next;
					continue;
				}
			}
			step->offset = literal;
			stack[depth++] = mba_immediate (state, mode, literal);
			continue;
		}
		const bool wide_mul = ch == 'L' && r_strs_equals_str (token, "L*");
		const bool right = (ch == '>' && r_strs_equals_str (token, ">>")) || (ch == 'L' && r_strs_equals_str (token, "LSR"));
		// A low-word projection cannot account for bits shifted down from the high word.
		const bool arithmetic = mba_arithmetic (ch);
		const bool supported = wide_mul || (right && state->bits == 64)
			|| (len == 1 && arithmetic) || (ch == '<' && len == 2 && token.a[1] == '<');
		const bool compound = arithmetic && len == 2 && token.a[1] == '=';
		if (supported || compound || (ch == '=' && len == 1)
				|| (ch == ':' && len == 2 && token.a[1] == '=')) {
			if (depth < 2) {
				return 0;
			}
			MbaOperand b = stack[--depth], a = stack[--depth];
			step->effect = wide_mul? MBA_LONG: supported? MBA_BINARY: MBA_ASSIGN;
			step->reads = mba_source (a);
			const char op = wide_mul? '*': right? '>': ch;
			ut16 n = project? 0: operand_value (state, a);
			if (supported || compound) {
				step->reads |= mba_source (b);
				// A projected register value is not an exact ESIL shift count.
				if (project || (ch == '<' && state->bits == 32 && !a.constant)) {
					n = 0;
				} else {
					n = mba_op (state, op, n, operand_value (state, b));
				}
				if (wide_mul) {
					state->stack_order = true;
					// L* pushes high then low. Only the low word is a modular product.
					stack[depth++] = (MbaOperand){0};
				}
			}
			MbaOperand computed = {0};
			if (exact && (!compound || known || op == '&' || op == '*')) {
				const MbaOperand ca = mba_trace_constant (state, values, known, a);
				if (supported || compound) {
					const MbaOperand cb = mba_trace_constant (state, values, known, b);
					mba_trace_binary (op, ca, cb, &computed);
				} else {
					computed = ca;
				}
			}
			if (supported) {
				MbaOperand result = { .value = n };
				if (exact) {
					result = computed;
				} else if (a.constant && b.constant) {
					if (linear) {
						result.constant = mba_eval (op, a.literal, b.literal, &result.literal);
					} else {
						result.constant = n && state->nodes[n].op == 'n';
					}
				}
				stack[depth++] = result;
			} else {
				if (!b.reg) {
					return 0;
				}
				if (mode == MBA_JOIN) {
					last_write = state->nsteps;
				}
				step->dst = b.reg - 1;
				const MbaReg *dst = &state->regs[step->dst];
				if (!compound) {
					mba_preserve (state, step, dst, a);
				}
				if (!project) {
					mba_write (state, &state->regs[dst->word], n, !compound && !a.reg);
				} else if (exact && (known || computed.constant)) {
					const ut64 bit = 1ULL << step->dst;
					known &= ~(dst->overlaps | bit);
					if (computed.constant && dst->item->type == R_REG_TYPE_GPR && dst->item->offset >= 0) {
						values[step->dst] = computed.literal & r_num_bitmask (dst->item->size);
						known |= bit;
					}
				}
			}
			continue;
		}
		// These existing ESIL operators affect only the stack and hidden flag
		// state. Their values are opaque, never used as an assumed constant.
		if (len == 2 && ch == '$') {
			const char f = token.a[1];
			const int pop = f != 'z' && f != 'p';
			if (pop && !mba_flag_index (f)) {
				return 0;
			}
			step->effect = MBA_FLAG;
			if (depth < pop || depth - pop == R_ARRAY_SIZE (stack)) {
				return 0;
			}
			if (pop) {
				step->reads = mba_source (stack[--depth]);
			}
			stack[depth++] = (MbaOperand){0};
			continue;
		}
		if (ch == '!' && len == 1) {
			if (!depth) {
				return 0;
			}
			MbaOperand *top = &stack[depth - 1];
			step->effect = MBA_UNARY;
			step->reads = mba_source (*top);
			ut64 value;
			if (exact) {
				*top = mba_trace_constant (state, values, known, *top);
				if (top->constant) {
					top->literal = !top->literal;
				}
			} else if (linear && top->constant) {
				top->literal = !top->literal;
			} else if (!project && mba_guard (state, *top, &value)) {
				*top = (MbaOperand){ .value = mba_literal (state, !value), .constant = true };
			} else {
				*top = (MbaOperand){ .inverted = top->reg };
			}
			continue;
		}
		if (ch == '=' && len == 2 && token.a[1] == '=') {
			if (depth < 2) {
				return 0;
			}
			step->effect = MBA_CMP;
			depth -= 2;
			step->reads = mba_source (stack[depth]) | mba_source (stack[depth + 1]);
			continue;
		}
		// A retained update needs the same incoming memory as a live store:
		// backwards memory demand stays set across both, even for partial aliases.
		const bool load = ch == '[' && len == 3;
		const bool store = ch == '=' && len == 4 && token.a[1] == '[';
		const bool update = arithmetic && ch != '*' && len == 5 && token.a[1] == '=' && token.a[2] == '[';
		if ((load || store || update) && token.b[-1] == ']' && mba_width (token.b[-2], update)) {
			state->memory |= load? 2: 1;
			// Never merge memory effects inside alternative arms.
			if (scopes[level].joined || (!project && state->partial) || depth < (load? 1: 2)) {
				return 0;
			}
			step->reads = mba_source (stack[depth - 1]);
			if (load) {
				step->effect = MBA_LOAD;
				stack[depth - 1] = (MbaOperand){0};
			} else {
				step->effect = MBA_STORE;
				depth -= 2;
				step->reads |= mba_source (stack[depth]);
			}
			continue;
		}
		// Unknown pure results may be dropped from the target slice. No control,
		// memory or potentially trapping division/modulo operation is ignored.
		if (right || r_strs_equals_str (token, "~") || r_strs_equals_str (token, "ASR")
				|| r_strs_equals_str (token, "ROR") || r_strs_equals_str (token, "CLZ")
				|| ((ch == '%' || ch == '/') && len == 1)
				|| r_strs_equals_str (token, "ROL") || r_strs_equals_str (token, "<")
				|| r_strs_equals_str (token, ">") || r_strs_equals_str (token, "<=")
				|| r_strs_equals_str (token, ">=")) {
			if (depth < 2) {
				return 0;
			}
			if (ch == '/' || ch == '%') {
				const MbaOperand divisor = stack[depth - 2];
				const bool literal = divisor.constant && (project? divisor.literal: state->nodes[divisor.value].literal);
				if (!literal) {
					// Recheck both arms structurally; no register write (including
					// aliases) may intervene between the test and the division.
					const MbaScope *scope = &scopes[level];
					if (mode != MBA_JOIN || !divisor.reg || divisor.reg != scope->tested
							|| scope->seen_else != scope->inverted || last_write > scope->start) {
						state->partial |= state->guarded;
						return 0;
					}
				}
				state->opaque |= ch == '/' && !project && !state->nodes[divisor.value].a;
			}
			step->effect = MBA_OPAQUE;
			step->reads = mba_source (stack[depth - 1]) | mba_source (stack[depth - 2]);
			depth--;
			if (R_UNLIKELY (!project && ch == '~' && len == 1 && !state->guarded && !state->memory && !state->opaque)) {
				stack[depth - 1] = mba_dag_signext (state, stack[depth - 1], stack[depth]);
			} else if (exact && (right || (ch == '~' && len == 1))) {
				const MbaOperand a = mba_trace_constant (state, values, known, stack[depth - 1]);
				const MbaOperand b = mba_trace_constant (state, values, known, stack[depth]);
				mba_trace_binary (right? '>': '~', a, b, &stack[depth - 1]);
			} else {
				stack[depth - 1] = (MbaOperand){0};
			}
			continue;
		}
		if (ch == 'N' && r_strs_equals_str (token, "NUM")) {
			if (!depth) {
				return 0;
			}
			MbaOperand *top = &stack[depth - 1];
			step->effect = MBA_UNARY;
			step->reads = mba_source (*top);
			if (exact) {
				*top = mba_trace_constant (state, values, known, *top);
			}
			top->value = project? 0: operand_value (state, *top);
			top->reg = 0;
			if (!top->constant) {
				top->alternatives = 0;
			}
			continue;
		}
		if ((ch == 'S' && r_strs_equals_str (token, "SWAP")) || (ch == 'R' && r_strs_equals_str (token, "ROT"))) {
			state->stack_order = true;
			int n = *token.a == 'S'? 2: 3;
			step->effect = n == 2? MBA_SWAP: MBA_ROT;
			if (depth < n) {
				return 0;
			}
			const MbaOperand first = stack[depth - n];
			int j;
			for (j = depth - n; j < depth - 1; j++) {
				stack[j] = stack[j + 1];
			}
			stack[depth - 1] = first;
			continue;
		}
		if (ch == 'P' && r_strs_equals_str (token, "POP")) {
			if (!depth) {
				return 0;
			}
			step->effect = MBA_POP;
			depth--;
			continue;
		}
		if (ch == 'D' && r_strs_equals_str (token, "DUP")) {
			if (!depth || depth == R_ARRAY_SIZE (stack)) {
				return 0;
			}
			step->effect = MBA_DUP;
			stack[depth] = stack[depth - 1];
			depth++;
			continue;
		}
		return 0;
	}
	state->complete = !state->incomplete && !depth && !level;
	if (exact && state->complete && !state->guarded && !state->memory) {
		const MbaOperand r = mba_trace_constant (state, values, known, (MbaOperand){ .reg = 1 });
		state->trace_known = r.constant;
		state->trace_constant = r.literal;
	}
	if (project || !state->complete || (!target->written && !state->guarded)) {
		return 0;
	}
	return mba_read (state, target);
}

// Keep each replay mode specialized without duplicating its caller.
static MBA_NOINLINE ut16 mba_path_dag(MbaState *state, MbaReg *target, const char *expr, const char *end, unsigned choices) {
	return mba_path (state, target, expr, end, choices, MBA_DAG);
}
static MBA_NOINLINE void mba_path_join(MbaState *state, const char *expr, const char *end) {
	mba_path (state, state->regs, expr, end, 0, MBA_JOIN);
}
static MBA_NOINLINE void mba_path_trace(MbaState *state, MbaReg *target, const char *expr, const char *end) {
	mba_path (state, target, expr, end, 0, MBA_TRACE);
}
static MBA_NOINLINE void mba_path_constant(MbaState *state, MbaReg *target, const char *expr, const char *end) {
	mba_path (state, target, expr, end, 0, MBA_TRACE_CONST);
}

// A partial overwrite contributes to a wider read without killing the old value.
static inline FUNC_ATTR_ALWAYS_INLINE bool mba_needed(const MbaState *state, ut64 *live, const MbaStep *step) {
	const MbaReg *reg = &state->regs[step->dst];
	const RRegItem *dst = reg->item;
	ut64 regs = *live & (reg->overlaps | (1ULL << step->dst));
	if (!step->preserved) {
		*live &= ~reg->covers;
		return regs != 0;
	}
	bool needed = false;
	while (regs) {
		const int j = r_bits_ctz64 (regs);
		const RRegItem *src = state->regs[j].item;
		regs &= regs - 1;
		if ((ut64)src->offset + src->size > (ut64)dst->offset + step->preserved) {
			needed = true;
			*live &= ~(reg->covers & (1ULL << j));
		}
	}
	return needed;
}

// Exact byte demands for addresses of the form base + constant. An
// unknown address, a base-register overwrite, or the bounded set filling
// up conservatively returns to the existing all-memory demand.
#define MBA_MEMORY_DEMANDS 16
typedef struct {
	ut64 offset;
	ut8 base, width, bytes; // one-based register slot; zero means unknown
} MbaMemoryRange;
typedef struct {
	MbaMemoryRange ranges[MBA_MEMORY_DEMANDS];
	ut64 bases, aliases, writes;
	unsigned count;
	bool unknown;
} MbaMemoryDemand;

// Require adjacent operands to exclude intervening writes. Use decoded
// operands, not a second expression parser.
static MBA_NOINLINE MbaMemoryRange mba_memory_range(const MbaState *state, int i) {
	const MbaStep *access = &state->trace[i];
	const unsigned width = access->token[access->length - 2] - '0';
	if (width < 1 || width > 8) {
		return (MbaMemoryRange){0};
	}
	unsigned base = 0;
	ut64 offset = 0;
	if (i > 0) {
		const MbaStep *op = access - 1;
		if (op->effect == MBA_RELATIVE) {
			base = op->reg;
			offset = op->offset;
		} else if (op->effect == MBA_VALUE) {
			base = op->reg;
		} else if (i >= 3 && op->effect == MBA_BINARY && op->length == 1
				&& op[-2].effect == MBA_VALUE && op[-1].effect == MBA_VALUE) {
			if (!op[-2].reg && (*op->token == '+' || *op->token == '-')) {
				base = op[-1].reg;
				offset = *op->token == '-'? 0 - op[-2].offset: op[-2].offset;
			} else if (!op[-1].reg && *op->token == '+') {
				base = op[-2].reg;
				offset = op[-1].offset;
			}
		}
	}
	if (base) {
		const RRegItem *item = state->regs[base - 1].item;
		if (item->type == R_REG_TYPE_GPR && item->size == 64 && item->offset >= 0) {
			return (MbaMemoryRange){ offset, base, width, (1U << width) - 1 };
		}
	}
	return (MbaMemoryRange){0};
}

static inline void mba_memory_forget(MbaMemoryDemand *mem) {
	mem->unknown = true;
	mem->bases = mem->aliases = mem->writes = 0;
	mem->count = 0;
}

static void mba_memory_add(const MbaState *state, MbaMemoryDemand *mem, MbaMemoryRange range) {
	if (!range.base) {
		mba_memory_forget (mem);
		return;
	}
	const ut64 bit = 1ULL << (range.base - 1);
	if (!mem->count) {
		mem->ranges[0] = range;
		mem->bases = bit;
		mem->aliases = bit | state->regs[range.base - 1].overlaps;
		mem->count = 1;
		return;
	}
	if (mem->bases & bit) {
		unsigned j;
		for (j = 0; j < mem->count; j++) {
			MbaMemoryRange *r = &mem->ranges[j];
			if (r->base != range.base) {
				continue;
			}
			const ut64 delta = range.offset - r->offset;
			if (!delta) {
				r->bytes |= range.bytes;
				r->width = R_MAX (r->width, range.width);
				return;
			}
			if (delta < 8 && !(((unsigned)range.bytes << delta) & ~(unsigned)r->bytes)) {
				return;
			}
		}
	}
	if (mem->count == MBA_MEMORY_DEMANDS) {
		mba_memory_forget (mem);
		return;
	}
	mem->ranges[mem->count++] = range;
	mem->bases |= bit;
	mem->aliases |= bit | state->regs[range.base - 1].overlaps;
}

// Translate store bytes into the load's coordinate system. Comparing
// both unsigned differences also handles intervals crossing address zero.
static inline unsigned mba_memory_overlap(const MbaMemoryRange *load, MbaMemoryRange store) {
	const ut64 delta = load->offset - store.offset;
	const ut64 other = store.offset - load->offset;
	return (delta < store.width? store.bytes >> delta:
		other < load->width? (unsigned)store.bytes << other: 0) & load->bytes;
}

// Different symbolic bases may alias. Only identical unchanged bases
// permit byte-range separation; modular offsets also cover wraparound.
static MBA_NOINLINE bool mba_memory_store(MbaState *state, MbaMemoryDemand *mem, int i) {
	const MbaMemoryRange store = mba_memory_range (state, i);
	const bool plain = state->trace[i].token[0] == '=';
	if (!store.base) {
		if (!plain) {
			mba_memory_forget (mem);
		}
		return true;
	}
	const ut64 bit = 1ULL << (store.base - 1);
	// No common base means possible aliasing, but no precise byte can
	// be removed from the demand. Avoid scanning unrelated ranges.
	if (!(mem->bases & bit)) {
		if (!plain) {
			mba_memory_add (state, mem, store);
		}
		return true;
	}
	// Most real stack windows have one outstanding interval.
	if (mem->count == 1) {
		MbaMemoryRange *load = mem->ranges;
		const unsigned overlap = mba_memory_overlap (load, store);
		if (!overlap) {
			return false;
		}
		if (!plain) {
			mba_memory_add (state, mem, store);
		} else if (!(load->bytes &= ~overlap)) {
			mem->count = 0;
			mem->bases = mem->aliases = 0;
		}
		return true;
	}
	bool keep = (mem->bases & ~bit) != 0, remains = false;
	unsigned j = 0;
	while (j < mem->count) {
		MbaMemoryRange *load = &mem->ranges[j];
		if (store.base != load->base) {
			j++;
			continue;
		}
		const unsigned overlap = mba_memory_overlap (load, store);
		if (overlap) {
			keep = true;
			if (plain) {
				load->bytes &= ~overlap;
				if (!load->bytes) {
					*load = mem->ranges[--mem->count];
					continue;
				}
			}
		}
		remains = true;
		j++;
	}
	if (!remains) {
		mem->bases &= ~bit;
		mem->aliases = mem->bases;
		ut64 bases = mem->bases;
		while (bases) {
			mem->aliases |= state->regs[r_bits_ctz64 (bases)].overlaps;
			bases &= bases - 1;
		}
	}
	// An update reads the old full-width value, including carry bytes.
	if (keep && !plain) {
		mba_memory_add (state, mem, store);
	}
	return keep;
}

// Accumulate physical writes between memory observations. Alias checks
// are needed only at the next live access, not at every scalar write.
static inline void mba_memory_barrier(MbaMemoryDemand *mem) {
	if (mem->writes & mem->aliases) {
		mba_memory_forget (mem);
	}
	mem->writes = 0;
}

// Bit zero denotes the top stack slot. Project each instruction onto its live
// outputs, then demand exactly the operands of the surviving instruction.
static inline FUNC_ATTR_ALWAYS_INLINE RStrBuf *mba_fallback_project(MbaState *state, const char *expr, bool precise) {
	typedef struct {
		ut64 regs;
		bool flags, memory;
	} Demand;
	struct {
		int end, other;
		Demand demand;
		ut32 stack;
	} joins[MBA_BRANCH_BITS];
	ut64 kept[MBA_PROJECT_STEPS / 64];
	memset (kept, 0, ((state->nsteps + 63) >> 6) * sizeof (*kept));
	int level = 0;
	MbaMemoryDemand mem;
	if (precise) {
		mem.unknown = false;
		mem.count = 0;
		mem.bases = mem.aliases = mem.writes = 0;
	}
	Demand live = { .regs = 1 }; // The requested register is always slot zero.
	ut32 stack = 0;
	int i;
	for (i = state->nsteps - 1; i >= 0; i--) {
		MbaStep *step = &state->trace[i];
		const bool top = stack & 1;
		const unsigned pair = stack & 3;
		bool keep = false;
		ut64 reads = step->reads;
		switch (step->effect) {
		case MBA_RELATIVE:
		case MBA_VALUE:
			// A push defers its register read. A relative expression
			// consumes the register now, even if its result is used later.
			reads = step->effect == MBA_RELATIVE? 1ULL << (step->reg - 1): 0;
			keep = top;
			stack >>= 1;
			break;
		case MBA_END:
			if (precise || level == MBA_BRANCH_BITS || stack > 1) {
				return r_strbuf_new (expr);
			}
			joins[level].end = i;
			joins[level].other = -1;
			joins[level].demand = live;
			joins[level++].stack = stack;
			break;
		case MBA_ELSE: {
			if (precise || !level || stack) {
				return r_strbuf_new (expr);
			}
			// Analyze each arm from the same outgoing demand.
			const int j = level - 1;
			joins[j].other = i;
			stack = joins[j].stack;
			const Demand other = live;
			live = joins[j].demand;
			joins[j].demand = other;
			break;
		}
		case MBA_IF:
			if (precise || !level || stack) {
				return r_strbuf_new (expr);
			}
			level--;
			live.regs |= joins[level].demand.regs;
			live.flags |= joins[level].demand.flags;
			live.memory |= joins[level].demand.memory;
			const unsigned end = joins[level].end;
			keep = (kept[end >> 6] >> (end & 63)) & 1;
			if (keep && joins[level].other >= 0) {
				const unsigned j = joins[level].other;
				kept[j >> 6] |= 1ULL << (j & 63);
			}
			stack = keep;
			break;
		case MBA_POP:
			stack <<= 1;
			break;
		case MBA_CMP:
			keep = live.flags;
			stack = (stack << 2) | (live.flags? 3: 0);
			live.flags = false;
			break;
		case MBA_FLAG:
			keep = top;
			state->live_opaque |= top;
			live.flags |= top;
			if (step->token[1] == 'z' || step->token[1] == 'p') {
				stack >>= 1;
			}
			break;
		case MBA_DUP:
			keep = pair == 3;
			stack = ((stack >> 2) << 1) | !!pair;
			break;
		case MBA_SWAP:
			keep = pair == 3;
			stack = (stack & ~3U) | (pair >> 1) | (top << 1);
			break;
		case MBA_ROT:
			keep = top && (stack & 6);
			if (keep && (stack & 7) != 7) {
				step->token = "SWAP";
				step->length = 4;
			}
			stack = (stack & ~7U) | ((stack & 6) >> 1) | (top << 2);
			break;
		case MBA_LONG:
			keep = pair != 0;
			if (pair == 1) {
				step->token = "*";
				step->length = 1;
			} else if (pair == 2) {
				step->token = "L*,POP";
				step->length = 6;
			}
			stack = (stack & ~3U) | (pair? 3: 0);
			break;
		case MBA_WEAK:
		case MBA_WEAK_FLAG:
			if (precise) {
				mem.writes |= 1ULL << step->dst;
			}
			keep = mba_needed (state, &live.regs, step);
			if (keep && step->effect == MBA_WEAK_FLAG) {
				state->live_opaque = live.flags = true;
			}
			break;
		case MBA_UPDATE:
		case MBA_BIND:
		case MBA_ASSIGN:
			if (precise) {
				mem.writes |= 1ULL << step->dst;
			}
			keep = mba_needed (state, &live.regs, step);
			if (live.flags && *step->token != ':') {
				// Strong writes supply old, cur and lastsz. Weak writes do not.
				live.regs |= 1ULL << step->dst;
				keep = true;
				live.flags = false;
			}
			if (step->effect == MBA_BIND) {
				stack = (stack << 1) | keep;
			} else if (step->effect == MBA_ASSIGN) {
				stack = (stack << 2) | (keep? 3: 0);
			}
			break;
		case MBA_STORE:
			if (live.flags) {
				return r_strbuf_new (expr);
			}
			keep = live.memory;
			if (keep && precise && !mem.unknown) {
				mba_memory_barrier (&mem);
				if (!mem.unknown) {
					keep = mba_memory_store (state, &mem, i);
				}
				live.memory = mem.unknown || mem.count;
			}
			stack = (stack << 2) | (keep? 3: 0);
			break;
		case MBA_OPAQUE:
			state->live_opaque |= top;
			// fallthrough
		case MBA_BINARY:
			if (live.flags && (*step->token == '<' || *step->token == '>')) {
				return r_strbuf_new (expr);
			}
			stack = ((stack >> 1) << 2) | (top? 3: 0);
			keep = top;
			break;
		case MBA_LOAD:
			if (live.flags) {
				return r_strbuf_new (expr);
			}
			live.memory |= top;
			if (top && precise && !mem.unknown) {
				mba_memory_barrier (&mem);
				if (!mem.unknown) {
					mba_memory_add (state, &mem, mba_memory_range (state, i));
				}
				state->live_opaque = true;
			}
			keep = top;
			break;
		case MBA_UNARY:
			keep = top;
			break;
		}
		if (keep) {
			kept[i >> 6] |= 1ULL << (i & 63);
			live.regs |= reads;
			// Once the complete straight-line suffix has no incoming demand,
			// no earlier instruction can influence its result.
			if (R_UNLIKELY (!(live.regs | stack) && !live.flags && !live.memory)
					&& (precise || !state->guarded)) {
				break;
			}
			if (!precise && level) {
				const unsigned j = joins[level - 1].end;
				kept[j >> 6] |= 1ULL << (j & 63);
			}
		}
	}
	if ((!precise && level) || stack) {
		return r_strbuf_new (expr);
	}
	state->live_opaque |= live.memory;
	RStrBuf *out = r_strbuf_new (NULL);
	if (!out) {
		return r_strbuf_new (expr);
	}
	MbaEmit emit;
	emit.out = out;
	emit.used = 0;
	bool nonempty = false;
	const bool contiguous = (precise || !state->guarded) && !state->stack_order;
	for (i = 0; i < state->nsteps;) {
		const unsigned word = (unsigned)i >> 6;
		const ut64 livebits = kept[word] & (UT64_MAX << (i & 63));
		if (!livebits) {
			i = (word + 1) * 64;
			continue;
		}
		i = word * 64 + r_bits_ctz64 (livebits);
		const MbaStep *step = &state->trace[i];
		RStrs span = r_strs_new (step->token, step->token + step->length);
		if (contiguous) {
			// A complete straight-line trace without stack rewrites has
			// exactly the original token spans. Skip a whole live run.
			unsigned w = word;
			ut64 dead = ~kept[w] & (UT64_MAX << (i & 63));
			while (!dead && (w + 1) * 64 < state->nsteps) {
				dead = ~kept[++w];
			}
			i = dead? R_MIN (state->nsteps, w * 64 + r_bits_ctz64 (dead)): state->nsteps;
			const MbaStep *last = &state->trace[i - 1];
			span.b = last->token + last->length;
		} else {
			i++;
			while (i < state->nsteps && (kept[i >> 6] & (1ULL << (i & 63)))
					&& *span.b == ',' && span.b + 1 == state->trace[i].token) {
				span.b += 1 + state->trace[i++].length;
			}
		}
		if (!nonempty && !*span.b) {
			if (!r_strbuf_append_n (out, span.a, r_strs_len (span))) {
				r_strbuf_free (out);
				return r_strbuf_new (expr);
			}
			break;
		}
		if ((nonempty && !mba_emit_bytes (&emit, ",", 1))
				|| !mba_emit_bytes (&emit, span.a, r_strs_len (span))) {
			r_strbuf_free (out);
			return r_strbuf_new (expr);
		}
		nonempty = true;
	}
	if (!r_strbuf_append_n (out, emit.buf, emit.used)) {
		r_strbuf_free (out);
		return r_strbuf_new (expr);
	}
	if (out && state->try_dfg && state->opaque && !state->guarded && !state->memory) {
		*state->try_dfg = true;
	}
	return out;
}

static MBA_NOINLINE RStrBuf *mba_fallback_memory(MbaState *state, const char *expr) {
	return mba_fallback_project (state, expr, true);
}

static RStrBuf *mba_fallback(MbaState *state, const char *expr) {
	// A replay may omit a live arm. Trace both arms once, without assuming
	// that a value or a predicate on one path holds on the other.
	if (state->partial || (state->nguards && state->npaths)) {
		state->nsteps = 0;
		state->complete = false;
		mba_path_join (state, expr, expr + strlen (expr));
	}
	if (!state->complete) {
		return r_strbuf_new (expr);
	}
	// Keep the register-only and guarded projection machine code free
	// of memory-range bookkeeping.
	if (state->memory == 3 && !state->guarded && state->low_alias) {
		return mba_fallback_memory (state, expr);
	}
	return mba_fallback_project (state, expr, false);
}

// Long uniform linear expressions need neither a node per operation nor a
// term per intermediate. The stack carries whole-word signatures, and
// bitwise operations are admitted only on bit-local Boolean values.
#define MBA_POLY_SIDE 16
typedef enum {
	MBA_STREAM_CONST, MBA_STREAM_BOOL, MBA_STREAM_LINEAR, MBA_STREAM_POLY, MBA_STREAM_MASKED, MBA_STREAM_DAG, MBA_STREAM_WORDPOLY, MBA_STREAM_HYBRID, MBA_STREAM_LAZY
} MbaStreamKind;
typedef struct {
	ut64 *rows;
	MbaStreamKind kind;
	unsigned arity;
	ut8 degree[2];
	bool dense;
} MbaStreamValue;

// In a uniform Boolean island with two inputs, every bit-local function
// is an affine combination of the whole words x, y and x&y. Keep those
// words as formal indeterminates through arithmetic: unlike per-bit
// multiplication this preserves every carry. Coefficients that cancel
// do so in the full modular ring, without empirical evaluation.
#define MBA_WORDPOLY_COEFS 10
static void mba_wordpoly_form(MbaStreamValue *v, ut64 mask) {
	if (v->kind == MBA_STREAM_WORDPOLY) {
		return;
	}
	const ut64 t = v->rows[0];
	memset (v->rows, 0, MBA_WORDPOLY_COEFS * sizeof (ut64));
	if (v->kind == MBA_STREAM_BOOL) {
		const ut64 a = t & 1, b = (t >> 1) & 1, c = (t >> 2) & 1, d = (t >> 3) & 1;
		v->rows[0] = (0 - a) & mask;
		v->rows[1] = (b - a) & mask;
		v->rows[2] = (c - a) & mask;
		v->rows[3] = (d + a - b - c) & mask;
	} else {
		v->rows[0] = t;
	}
	v->kind = MBA_STREAM_WORDPOLY;
}

static bool mba_wordpoly_op(MbaStreamValue *a, MbaStreamValue *b, char op, ut64 mask, int *budget) {
	if (a->kind == MBA_STREAM_CONST || b->kind == MBA_STREAM_CONST) {
		const bool ac = a->kind == MBA_STREAM_CONST;
		MbaStreamValue *v = ac? b: a;
		const ut64 c = ac? a->rows[0]: b->rows[0];
		if (op == '*' && !c) {
			a->kind = MBA_STREAM_CONST;
			a->rows[0] = 0;
			return true;
		}
		if ((op == '*' && c == 1) || (!c && (op == '+' || ac))) {
			if (ac) {
				const unsigned n = b->kind == MBA_STREAM_WORDPOLY? MBA_WORDPOLY_COEFS: 1;
				memcpy (a->rows, b->rows, n * sizeof (ut64));
				a->kind = b->kind;
			}
			return true;
		}
		mba_wordpoly_form (v, mask);
		if (op == '*') {
			int i;
			for (i = 0; i < MBA_WORDPOLY_COEFS; i++) {
				a->rows[i] = (v->rows[i] * c) & mask;
			}
		} else if (op == '-' && !ac) {
			int i;
			for (i = 0; i < MBA_WORDPOLY_COEFS; i++) {
				a->rows[i] = (0 - v->rows[i]) & mask;
			}
			a->rows[0] = (a->rows[0] + c) & mask;
		} else {
			if (ac) {
				memcpy (a->rows, v->rows, MBA_WORDPOLY_COEFS * sizeof (ut64));
			}
			a->rows[0] = (a->rows[0] + (op == '+'? c: 0 - c)) & mask;
		}
		a->kind = MBA_STREAM_WORDPOLY;
		return true;
	}

	mba_wordpoly_form (a, mask);
	mba_wordpoly_form (b, mask);
	// Indices 1..3 are linear; 4..9 are their six symmetric products.
	static const ut8 pair[4][4] = {
		{0, 1, 2, 3}, {1, 4, 5, 6}, {2, 5, 7, 8}, {3, 6, 8, 9}
	};
	int i;
	if (op == '*') {
		ut64 out[MBA_WORDPOLY_COEFS] = {0};
		for (i = 0; i < MBA_WORDPOLY_COEFS; i++) {
			if (!a->rows[i]) {
				continue;
			}
			int j;
			for (j = 0; j < MBA_WORDPOLY_COEFS; j++) {
				if (!b->rows[j]) {
					continue;
				}
				if (--*budget < 0 || (i && j && (i >= 4 || j >= 4))) {
					return false;
				}
				const unsigned k = !i? j: !j? i: pair[i][j];
				out[k] += a->rows[i] * b->rows[j];
			}
		}
		for (i = 0; i < MBA_WORDPOLY_COEFS; i++) {
			a->rows[i] = out[i] & mask;
		}
	} else {
		for (i = 0; i < MBA_WORDPOLY_COEFS; i++) {
			a->rows[i] = (b->rows[i] + (op == '+'? a->rows[i]: 0 - a->rows[i])) & mask;
		}
	}
	return true;
}

// The monomial words W[S] = AND of the inputs in S form an exact
// uniform-linear basis. Keep their symmetric quadratic products in
// the whole-word ring, not pointwise Boolean multiplication. The
// triangular index depends only on S, so newly discovered inputs
// extend the basis without relabeling existing coefficients.
#define MBA_HYBRID_INPUTS 5
#define MBA_HYBRID_WORDS (1U << MBA_HYBRID_INPUTS)
#define MBA_HYBRID_COEFS (MBA_HYBRID_WORDS * (MBA_HYBRID_WORDS + 1) / 2)

static inline unsigned mba_hybrid_index(unsigned a, unsigned b) {
	if (a > b) {
		const unsigned t = a;
		a = b;
		b = t;
	}
	return b * (b + 1) / 2 + a;
}

static void mba_hybrid_form(MbaStreamValue *v, unsigned nin, ut64 mask) {
	const unsigned rows = 1U << nin;
	const unsigned count = mba_hybrid_index (rows - 1, rows - 1) + 1;
	if (v->kind == MBA_STREAM_HYBRID) {
		const unsigned prev = (1U << v->arity) - 1;
		const unsigned used = mba_hybrid_index (prev, prev) + 1;
		if (used < count) {
			memset (v->rows + used, 0, (count - used) * sizeof (ut64));
			v->arity = nin;
		}
		return;
	}
	const ut64 scalar = v->rows[0];
	memset (v->rows, 0, count * sizeof (ut64));
	v->arity = nin;
	v->degree[0] = v->kind == MBA_STREAM_BOOL? 1: 0;
	if (v->kind == MBA_STREAM_BOOL) {
		ut64 d[MBA_HYBRID_WORDS];
		unsigned i, r;
		for (r = 0; r < rows; r++) {
			d[r] = (scalar >> r) & 1;
		}
		for (i = 1; i < rows; i *= 2) {
			for (r = 0; r < rows; r++) {
				if (r & i) {
					d[r] -= d[r ^ i];
				}
			}
		}
		v->rows[0] = (0 - d[0]) & mask;
		for (r = 1; r < rows; r++) {
			v->rows[mba_hybrid_index (0, r)] = d[r] & mask;
		}
	} else {
		v->rows[0] = scalar;
	}
	v->kind = MBA_STREAM_HYBRID;
}

// The degree tag is an upper bound. Recheck it only before multiplying
// two nonscalar operands; addition may have cancelled the highest terms.
static unsigned mba_hybrid_degree(MbaStreamValue *v, unsigned words) {
	unsigned i, j;
	if (v->degree[0] == 2) {
		for (j = 1; j < words; j++) {
			for (i = 1; i <= j; i++) {
				if (v->rows[mba_hybrid_index (i, j)]) {
					return 2;
				}
			}
		}
	}
	for (i = 1; i < words; i++) {
		if (v->rows[mba_hybrid_index (0, i)]) {
			return v->degree[0] = 1;
		}
	}
	return v->degree[0] = 0;
}

static bool mba_hybrid_op(MbaStreamValue *a, MbaStreamValue *b, char op, unsigned nin, ut64 mask, int *budget) {
	const unsigned words = 1U << nin, count = mba_hybrid_index (words - 1, words - 1) + 1;
	mba_hybrid_form (a, nin, mask);
	mba_hybrid_form (b, nin, mask);
	unsigned i;
	if (op != '*') {
		// The common operation adds a linear term to a quadratic partial
		// sum. Its quadratic coefficients need not be touched at all.
		const bool linear_only = (a->degree[0] < 2 && b->degree[0] < 2)
			|| (op == '+' && a->degree[0] == 2 && b->degree[0] < 2);
		if ((*budget -= linear_only? words: count) < 0) {
			return false;
		}
		if (linear_only) {
			for (i = 0; i < words; i++) {
				const unsigned k = mba_hybrid_index (0, i);
				a->rows[k] = (b->rows[k] + (op == '+'? a->rows[k]: 0 - a->rows[k])) & mask;
			}
		} else {
			for (i = 0; i < count; i++) {
				a->rows[i] = (b->rows[i] + (op == '+'? a->rows[i]: 0 - a->rows[i])) & mask;
			}
		}
		a->degree[0] = R_MAX (a->degree[0], b->degree[0]);
		return true;
	}
	// Literal multiplication is vastly more frequent than general
	// polynomial multiplication. Do not scan all quadratic slots.
	if (a->degree[0] && b->degree[0]) {
		mba_hybrid_degree (a, words);
		mba_hybrid_degree (b, words);
	}
	if (!a->degree[0] || !b->degree[0]) {
		MbaStreamValue *v = !a->degree[0]? b: a;
		const ut64 k = !a->degree[0]? a->rows[0]: b->rows[0];
		if ((*budget -= v->degree[0] < 2? words: count) < 0) {
			return false;
		}
		if (!k) {
			memset (a->rows, 0, count * sizeof (ut64));
			a->degree[0] = 0;
			return true;
		}
		if (v->degree[0] < 2) {
			for (i = 0; i < words; i++) {
				const unsigned t = mba_hybrid_index (0, i);
				a->rows[t] = (k * v->rows[t]) & mask;
			}
		} else {
			for (i = 0; i < count; i++) {
				a->rows[i] = (k * v->rows[i]) & mask;
			}
		}
		a->degree[0] = v->degree[0];
		return true;
	}
	if (a->degree[0] == 2 || b->degree[0] == 2) {
		return false;
	}
	ut64 out[MBA_HYBRID_COEFS] = {0};
	unsigned j;
	for (i = 0; i < words; i++) {
		const ut64 x = a->rows[mba_hybrid_index (0, i)];
		if (!x) {
			continue;
		}
		for (j = 0; j < words; j++) {
			const ut64 y = b->rows[mba_hybrid_index (0, j)];
			if (y) {
				if (--*budget < 0) {
					return false;
				}
				out[mba_hybrid_index (i, j)] += x * y;
			}
		}
	}
	for (i = 0; i < count; i++) {
		a->rows[i] = out[i] & mask;
	}
	a->degree[0] = 2;
	return true;
}

static bool mba_hybrid_boolean(MbaStreamValue *v, unsigned nin, ut64 mask) {
	if (v->kind != MBA_STREAM_HYBRID) {
		return false;
	}
	mba_hybrid_form (v, nin, mask);
	const unsigned rows = 1U << nin;
	ut64 d[MBA_HYBRID_WORDS];
	d[0] = v->rows[0];
	unsigned i, j;
	for (j = 1; j < rows; j++) {
		d[j] = 0 - v->rows[mba_hybrid_index (0, j)];
		for (i = 1; i <= j; i++) {
			if (v->rows[mba_hybrid_index (i, j)]) {
				return false;
			}
		}
	}
	for (i = 1; i < rows; i *= 2) {
		for (j = 0; j < rows; j++) {
			if (j & i) {
				d[j] += d[j ^ i];
			}
		}
	}
	ut64 table = 0;
	for (j = 0; j < rows; j++) {
		const ut64 c = d[j] & mask;
		if (c && c != mask) {
			return false;
		}
		table |= (ut64)!!c << j;
	}
	for (i = rows; i < 64; i *= 2) {
		table |= table << i;
	}
	v->rows[0] = table;
	v->kind = MBA_STREAM_BOOL;
	return true;
}

// Combine equal modular weights before multiplying. In particular a
// negative non-unit coefficient needs only one multiplication, not a
// positive multiplication followed by a separate negation.
static ut16 mba_grouped_extract(MbaAlgebra *alg, const MbaForm *p, ut16 best) {
	if (alg->failed || !best || alg->nodes[best].cost < 2 || p->count > 32) {
		return best;
	}
	MbaAlgebra trial = *alg;
	ut32 visited = 0;
	ut16 sums[2] = {0};
	unsigned i;
	for (i = 0; i < p->count; i++) {
		if (visited & (1U << i)) {
			continue;
		}
		const MbaTerm t = alg->terms[p->first + i];
		const ut64 c = t.coefficient;
		ut16 group = mba_word_term (&trial, t);
		unsigned j;
		for (j = i + 1; j < p->count; j++) {
			const MbaTerm u = alg->terms[p->first + j];
			if (u.coefficient == c) {
				visited |= 1U << j;
				group = mba_intern (&trial, '+', group, mba_word_term (&trial, u), 0);
			}
		}
		const bool neg = c == alg->mask;
		if (c != 1 && !neg) {
			group = mba_intern (&trial, '*', group, mba_number (&trial, c), 0);
		}
		sums[neg] = sums[neg]? mba_intern (&trial, '+', sums[neg], group, 0): group;
	}
	if (p->constant) {
		const ut16 c = mba_number (&trial, p->constant);
		sums[0] = sums[0]? mba_intern (&trial, '+', sums[0], c, 0): c;
	}
	ut16 id = sums[0]? sums[0]: mba_number (&trial, 0);
	if (sums[1]) {
		id = mba_intern (&trial, '-', sums[1], id, 0);
	}
	if (id && !trial.failed && trial.nodes[id].cost < alg->nodes[best].cost) {
		*alg = trial;
		return id;
	}
	return best;
}

static ut16 mba_hybrid_linear_emit(MbaAlgebra *alg, const ut64 *coef, MbaReg *const *inputs, unsigned nin) {
	MbaAlgebra linear;
	MbaTerm terms[MBA_TERMS];
	mba_alg_init (&linear, terms, alg->mask, MBA_PRODUCTS, false);
	unsigned i;
	for (i = 0; i < nin; i++) {
		linear.atoms[linear.natoms++] = linear.nnodes;
		linear.nodes[linear.nnodes++] = (MbaNode){ .op = 'i', .input = inputs[i]->item->name };
	}
	MbaForm p = { .constant = coef[0] };
	for (i = 1; i < (1U << nin); i++) {
		mba_accumulate (&linear, &p, (MbaTerm){ i, alg->mask, coef[i] });
	}
	ut16 id = mba_extract (&linear, &p, 0);
	if (!id || linear.failed) {
		return 0;
	}
	id = mba_affine_pair (&linear, &p, id);
	id = mba_grouped_extract (&linear, &p, id);
	id = mba_uniform_extract (&linear, &p, id);
	ut16 map[MBA_NODES] = {0};
	return mba_signature_import (alg, &linear, id, map);
}

static ut16 mba_hybrid_quadratic_emit(MbaAlgebra *alg, const ut64 *coef, unsigned rows, ut16 sum) {
	unsigned i, j;
	for (j = 1; j < rows; j++) {
		for (i = 1; i <= j; i++) {
			const ut64 c = coef[mba_hybrid_index (i, j)];
			if (!c) {
				continue;
			}
			const ut16 a = mba_word_term (alg, (MbaTerm){ i, alg->mask, 1 });
			const ut16 b = mba_word_term (alg, (MbaTerm){ j, alg->mask, 1 });
			ut16 term = mba_intern (alg, '*', a, b, 0);
			if (c != 1) {
				term = mba_intern (alg, '*', term, mba_number (alg, c), 0);
			}
			sum = sum? mba_intern (alg, '+', sum, term, 0): term;
		}
	}
	return alg->failed? 0: sum;
}

// Interpret the symmetric quadratic coefficients as weighted edges
// between monomial words. A shared vertex factors out of its incident
// terms; re-synthesis of the remaining linear form may reduce it again.
static ut16 mba_hybrid_factor(MbaAlgebra *alg, const ut64 *coef, unsigned nin,
		MbaReg *const *inputs, ut16 sum) {
	const unsigned rows = 1U << nin, count = mba_hybrid_index (rows - 1, rows - 1) + 1;
	ut64 rest[MBA_HYBRID_COEFS];
	memcpy (rest, coef, count * sizeof (ut64));
	for (;;) {
		unsigned degrees[MBA_HYBRID_WORDS] = {0}, i, j;
		for (j = 1; j < rows; j++) {
			for (i = 1; i <= j; i++) {
				if (rest[mba_hybrid_index (i, j)]) {
					degrees[i]++;
					degrees[j] += i != j;
				}
			}
		}
		unsigned best = 0, score = 0;
		for (i = 1; i < rows; i++) {
			if (degrees[i] >= 2) {
				const unsigned saving = (degrees[i] - 1) * r_bits_popcount32 (i);
				if (saving > score) {
					best = i;
					score = saving;
				}
			}
		}
		if (!best) {
			break;
		}
		ut64 terms[MBA_HYBRID_WORDS] = {0};
		for (j = 1; j < rows; j++) {
			const unsigned k = mba_hybrid_index (best, j);
			terms[j] = rest[k];
			rest[k] = 0;
		}
		const ut16 inner = mba_hybrid_linear_emit (alg, terms, inputs, nin);
		const ut16 word = mba_word_term (alg, (MbaTerm){ best, alg->mask, 1 });
		if (!inner || !word || alg->failed) {
			return 0;
		}
		const ut16 term = mba_intern (alg, '*', word, inner, 0);
		sum = sum? mba_intern (alg, '+', sum, term, 0): term;
	}
	return mba_hybrid_quadratic_emit (alg, rest, rows, sum);
}

static ut16 mba_hybrid_extract(MbaAlgebra *alg, MbaStreamValue *v, MbaReg *const *inputs, unsigned nin) {
	mba_hybrid_form (v, nin, alg->mask);
	unsigned i, j;
	for (i = 0; i < nin; i++) {
		alg->atoms[alg->natoms++] = alg->nnodes;
		alg->nodes[alg->nnodes++] = (MbaNode){ .op = 'i', .input = inputs[i]->item->name };
	}
	const unsigned rows = 1U << nin;
	ut64 coef[MBA_HYBRID_WORDS];
	for (i = 0; i < rows; i++) {
		coef[i] = v->rows[mba_hybrid_index (0, i)];
	}
	const ut16 id = mba_hybrid_linear_emit (alg, coef, inputs, nin);
	if (!id || alg->failed) {
		return 0;
	}
	const MbaNode *n = &alg->nodes[id];
	const ut16 sum = n->op == 'n' && !n->literal? 0: id;
	unsigned degree[MBA_HYBRID_WORDS] = {0};
	bool shared = false;
	for (j = 1; j < rows; j++) {
		for (i = 1; i <= j; i++) {
			if (v->rows[mba_hybrid_index (i, j)]) {
				shared |= degree[i]++ != 0;
				if (i != j) {
					shared |= degree[j]++ != 0;
				}
			}
		}
	}
	if (shared) {
		MbaAlgebra trial = *alg;
		const ut16 factored = mba_hybrid_factor (&trial, v->rows, nin, inputs, sum);
		const ut16 raw = mba_hybrid_quadratic_emit (alg, v->rows, rows, sum);
		if (factored && !trial.failed && (!raw || alg->failed || trial.nodes[factored].cost < alg->nodes[raw].cost)) {
			mba_select_graph (alg, &trial, factored);
			return factored;
		}
		return raw;
	}
	const ut16 raw = mba_hybrid_quadratic_emit (alg, v->rows, rows, sum);
	return raw? raw: alg->failed? 0: mba_number (alg, 0);
}

static ut64 mba_stream_row(const MbaStreamValue *v, unsigned row, ut64 scalar) {
	return v->kind == MBA_STREAM_LINEAR? v->rows[row & ((1U << v->arity) - 1)]
		: v->kind == MBA_STREAM_BOOL? 0 - ((scalar >> row) & 1): scalar;
}

// A proved uniform affine signature may be bit-local even after
// arithmetic cancellation. Every complete Boolean column must be
// exactly zero or all ones in the observed modular word.
static bool mba_linear_boolean(MbaStreamValue *v, ut64 mask) {
	if (v->kind != MBA_STREAM_LINEAR) {
		return false;
	}
	unsigned rows = 1U << v->arity;
	ut64 table = 0;
	unsigned r;
	for (r = 0; r < rows; r++) {
		const ut64 c = v->rows[r] & mask;
		if (c && c != mask) {
			return false;
		}
		table |= (ut64)!!c << r;
	}
	while (rows < 64) {
		table |= table << rows;
		rows *= 2;
	}
	v->rows[0] = table;
	v->kind = MBA_STREAM_BOOL;
	return true;
}

// Materialize an operand once per arithmetic operation. The hot loops
// can then process dense signature rows without a mode switch per row.
static void mba_linear_rows(MbaStreamValue *v, unsigned nin, ut64 mask) {
	const unsigned rows = 1U << nin;
	unsigned i;
	if (v->kind == MBA_STREAM_LINEAR) {
		const unsigned prev = 1U << v->arity;
		for (i = prev; i < rows; i += prev) {
			memcpy (v->rows + i, v->rows, prev * sizeof (ut64));
		}
	} else {
		const ut64 c = v->rows[0];
		if (v->kind == MBA_STREAM_BOOL) {
			for (i = 0; i < rows; i++) {
				v->rows[i] = (0 - ((c >> i) & 1)) & mask;
			}
		} else {
			for (i = 0; i < rows; i++) {
				v->rows[i] = c;
			}
		}
	}
	v->kind = MBA_STREAM_LINEAR;
	v->arity = nin;
}

static void mba_linear_op(MbaStreamValue *a, MbaStreamValue *b, char op, unsigned nin, ut64 mask) {
	const unsigned rows = 1U << nin;
	unsigned i;
	const bool al = a->kind == MBA_STREAM_LINEAR, bl = b->kind == MBA_STREAM_LINEAR;
	const bool ab = a->kind == MBA_STREAM_BOOL, bb = b->kind == MBA_STREAM_BOOL;
	const ut64 x = a->rows[0], y = b->rows[0];
	if (al) {
		mba_linear_rows (a, nin, mask);
	}
	if (bl) {
		mba_linear_rows (b, nin, mask);
	}
	if (op == '*') {
		const bool ac = a->kind == MBA_STREAM_CONST;
		const MbaStreamValue *v = ac? b: a;
		const ut64 c = ac? x: y;
		if (v->kind == MBA_STREAM_BOOL) {
			const ut64 bits = v->rows[0], neg = (0 - c) & mask;
			for (i = 0; i < rows; i++) {
				a->rows[i] = (0 - ((bits >> i) & 1)) & neg;
			}
		} else {
			for (i = 0; i < rows; i++) {
				a->rows[i] = (v->rows[i] * c) & mask;
			}
		}
	} else if (al && bl) {
		if (op == '+') {
			for (i = 0; i < rows; i++) {
				a->rows[i] = (a->rows[i] + b->rows[i]) & mask;
			}
		} else {
			for (i = 0; i < rows; i++) {
				a->rows[i] = (b->rows[i] - a->rows[i]) & mask;
			}
		}
	} else if (al && !bb) {
		if (op == '+') {
			for (i = 0; i < rows; i++) {
				a->rows[i] = (a->rows[i] + y) & mask;
			}
		} else {
			for (i = 0; i < rows; i++) {
				a->rows[i] = (y - a->rows[i]) & mask;
			}
		}
	} else if (bl && !ab) {
		const ut64 c = op == '+'? x: 0 - x;
		for (i = 0; i < rows; i++) {
			a->rows[i] = (b->rows[i] + c) & mask;
		}
	} else {
		// A Boolean signature contributes one all-zero/all-one word per row.
		for (i = 0; i < rows; i++) {
			const ut64 u = al? a->rows[i]: ab? 0 - ((x >> i) & 1): x;
			const ut64 v = bl? b->rows[i]: bb? 0 - ((y >> i) & 1): y;
			a->rows[i] = (v + (op == '+'? u: 0 - u)) & mask;
		}
	}
	a->kind = MBA_STREAM_LINEAR;
	a->arity = nin;
}

static ut64 mba_poly_at(const MbaStreamValue *v, unsigned x, unsigned y) {
	if (v->kind == MBA_STREAM_CONST) {
		return x || y? 0: v->rows[0];
	}
	return v->dense? v->rows[y * MBA_POLY_SIDE + x]
		: x == v->degree[0] && y == v->degree[1]? v->rows[0]: 0;
}

static bool mba_poly_op(MbaStreamValue *a, const MbaStreamValue *b, char op, int *budget) {
	const bool ad = a->kind == MBA_STREAM_POLY && a->dense;
	const bool bd = b->kind == MBA_STREAM_POLY && b->dense;
	const unsigned ax = a->kind == MBA_STREAM_POLY? a->degree[0]: 0;
	const unsigned ay = a->kind == MBA_STREAM_POLY? a->degree[1]: 0;
	const unsigned bx = b->kind == MBA_STREAM_POLY? b->degree[0]: 0;
	const unsigned by = b->kind == MBA_STREAM_POLY? b->degree[1]: 0;
	const unsigned dx = op == '*'? ax + bx: R_MAX (ax, bx);
	const unsigned dy = op == '*'? ay + by: R_MAX (ay, by);
	if (dx >= MBA_POLY_SIDE || dy >= MBA_POLY_SIDE) {
		return false;
	}
	if (!ad && !bd && (op == '*' || (ax == bx && ay == by))) {
		mba_eval (op, a->rows[0], b->rows[0], &a->rows[0]);
		a->dense = false;
	} else if (op == '*') {
		// Charge formal rectangular work, even for sparse zero coefficients.
		const int cost = (ad? (ax + 1) * (ay + 1): 1) * (bd? (bx + 1) * (by + 1): 1);
		if ((*budget -= cost) < 0) {
			return false;
		}
		if (ad && !bd && !bx && !by) {
			const ut64 c = b->rows[0];
			unsigned y;
			for (y = 0; y <= ay; y++) {
				unsigned x;
				for (x = 0; x <= ax; x++) {
					a->rows[y * MBA_POLY_SIDE + x] *= c;
				}
			}
		} else if (!ad && bd) {
			const ut64 c = a->rows[0];
			memset (a->rows, 0, MBA_POLY_SIDE * MBA_POLY_SIDE * sizeof (ut64));
			unsigned y;
			for (y = 0; y <= by; y++) {
				unsigned x;
				for (x = 0; x <= bx; x++) {
					a->rows[(y + ay) * MBA_POLY_SIDE + x + ax] = c * b->rows[y * MBA_POLY_SIDE + x];
				}
			}
		} else {
			ut64 tmp[MBA_POLY_SIDE * MBA_POLY_SIDE] = {0};
			unsigned y;
			for (y = 0; y <= ay; y++) {
				unsigned x;
				for (x = 0; x <= ax; x++) {
					const ut64 c = a->rows[y * MBA_POLY_SIDE + x];
					if (!c) {
						continue;
					}
					if (!bd) {
						tmp[(y + by) * MBA_POLY_SIDE + x + bx] = c * b->rows[0];
						continue;
					}
					unsigned j;
					for (j = 0; j <= by; j++) {
						unsigned i;
						for (i = 0; i <= bx; i++) {
							tmp[(y + j) * MBA_POLY_SIDE + x + i] += c * b->rows[j * MBA_POLY_SIDE + i];
						}
					}
				}
			}
			memcpy (a->rows, tmp, sizeof (tmp));
		}
		a->dense = true;
	} else {
		// Materialize the left stack slot once, then accumulate the other.
		if (!ad) {
			const ut64 c = a->rows[0];
			memset (a->rows, 0, MBA_POLY_SIDE * MBA_POLY_SIDE * sizeof (ut64));
			a->rows[ay * MBA_POLY_SIDE + ax] = c;
		}
		if (op == '-') {
			unsigned y;
			for (y = 0; y <= ay; y++) {
				unsigned x;
				for (x = 0; x <= ax; x++) {
					const unsigned i = y * MBA_POLY_SIDE + x;
					a->rows[i] = 0 - a->rows[i];
				}
			}
		}
		unsigned y;
		for (y = bd? 0: by; y <= by; y++) {
			unsigned x;
			for (x = bd? 0: bx; x <= bx; x++) {
				a->rows[y * MBA_POLY_SIDE + x] += mba_poly_at (b, x, y);
			}
		}
		a->dense = true;
	}
	a->kind = MBA_STREAM_POLY;
	a->degree[0] = dx;
	a->degree[1] = dy;
	return true;
}

// Semi-linear expressions are sums of scaled bit-local words. Keep their
// all-zero value and normalized differences for each bit and Boolean input
// assignment. These are complete columns, never random/sampled acceptance.
#define MBA_SEMI_VARS 4
#define MBA_SEMI_BUDGET 2000000

static ut64 mba_semi_delta(const MbaStreamValue *v, const ut64 *data, unsigned row, unsigned bit, unsigned width) {
	if (v->kind == MBA_STREAM_CONST) {
		return 0;
	}
	row &= (1U << v->arity) - 1;
	if (!row) {
		return 0;
	}
	if (v->kind == MBA_STREAM_BOOL) {
		return ((data[row] >> bit) & 1) - ((data[0] >> bit) & 1);
	}
	return data[1 + (row - 1) * width + bit];
}

// Materialize each operand's complete normalized columns once. Keep
// kind/arity dispatch outside arithmetic's hot contiguous row loops.
static void mba_semi_materialize(MbaStreamValue *v, unsigned nin, unsigned width) {
	const unsigned rows = 1U << nin;
	if (v->kind == MBA_STREAM_LINEAR) {
		const unsigned old = 1U << v->arity;
		unsigned r;
		for (r = rows; r-- > old;) {
			ut64 *dst = &v->rows[1 + (r - 1) * width];
			const unsigned source = r & (old - 1);
			if (source) {
				memcpy (dst, &v->rows[1 + (source - 1) * width], width * sizeof (ut64));
			} else {
				memset (dst, 0, width * sizeof (ut64));
			}
		}
	} else if (v->kind == MBA_STREAM_BOOL) {
		const unsigned old = 1U << v->arity;
		ut64 saved[1 << MBA_SEMI_VARS];
		memcpy (saved, v->rows, old * sizeof (ut64));
		const ut64 base = saved[0];
		unsigned r;
		for (r = 1; r < rows; r++) {
			const ut64 u = saved[r & (old - 1)];
			ut64 *dst = &v->rows[1 + (r - 1) * width];
			if (u == base) {
				memset (dst, 0, width * sizeof (ut64));
				continue;
			}
			unsigned bit;
			for (bit = 0; bit < width; bit++) {
				dst[bit] = ((u >> bit) & 1) - ((base >> bit) & 1);
			}
		}
	} else {
		memset (v->rows + 1, 0, (rows - 1) * width * sizeof (ut64));
	}
	v->kind = MBA_STREAM_LINEAR;
	v->arity = nin;
}

// The stack slots are disjoint. Once both tables have the current
// arity there is no repeated-row indexing, and the contiguous loop
// can be vectorized. Only expansion requires descending row order.
static inline void mba_semi_bitwise(MbaStreamValue *a, MbaStreamValue *b, char op, unsigned nin) {
	const unsigned rows = 1U << nin;
	const bool ac = a->kind == MBA_STREAM_CONST, bc = b->kind == MBA_STREAM_CONST;
	const unsigned am = ac? 0: (1U << a->arity) - 1;
	const unsigned bm = bc? 0: (1U << b->arity) - 1;
	const ut64 x = a->rows[0], y = b->rows[0];
	ut64 *restrict dst = a->rows;
	const ut64 *restrict src = b->rows;
	unsigned r;
	if (am == rows - 1 && bm == rows - 1) {
		switch (op) {
		case '&':
			for (r = 0; r < rows; r++) { dst[r] &= src[r]; }
			break;
		case '|':
			for (r = 0; r < rows; r++) { dst[r] |= src[r]; }
			break;
		default:
			for (r = 0; r < rows; r++) { dst[r] ^= src[r]; }
			break;
		}
	} else if (bc && am == rows - 1) {
		switch (op) {
		case '&':
			for (r = 0; r < rows; r++) { dst[r] &= y; }
			break;
		case '|':
			for (r = 0; r < rows; r++) { dst[r] |= y; }
			break;
		default:
			for (r = 0; r < rows; r++) { dst[r] ^= y; }
			break;
		}
	} else if (ac && bm == rows - 1) {
		switch (op) {
		case '&':
			for (r = 0; r < rows; r++) { dst[r] = x & src[r]; }
			break;
		case '|':
			for (r = 0; r < rows; r++) { dst[r] = x | src[r]; }
			break;
		default:
			for (r = 0; r < rows; r++) { dst[r] = x ^ src[r]; }
			break;
		}
	} else {
		switch (op) {
		case '&':
			for (r = rows; r-- > 0;) { dst[r] = dst[r & am] & src[r & bm]; }
			break;
		case '|':
			for (r = rows; r-- > 0;) { dst[r] = dst[r & am] | src[r & bm]; }
			break;
		default:
			for (r = rows; r-- > 0;) { dst[r] = dst[r & am] ^ src[r & bm]; }
			break;
		}
	}
	a->kind = MBA_STREAM_BOOL;
	a->arity = nin;
}

static bool mba_semi_op(MbaStreamValue *a, MbaStreamValue *b, char op,
		unsigned nin, unsigned width, ut64 mask, int *budget) {
	const unsigned rows = 1U << nin;
	const ut64 x = a->rows[0], y = b->rows[0];
	const bool ac = a->kind == MBA_STREAM_CONST, bc = b->kind == MBA_STREAM_CONST;
	if (op == '&' || op == '|' || op == '^') {
		if ((*budget -= rows) < 0 || a->kind == MBA_STREAM_LINEAR || b->kind == MBA_STREAM_LINEAR) {
			return false;
		}
		mba_semi_bitwise (a, b, op, nin);
		return true;
	}
	if (op == '*' && !ac && !bc) {
		return false;
	}
	const unsigned count = (rows - 1) * width;
	if ((*budget -= count) < 0) {
		return false;
	}
	unsigned i;
	if (op == '*') {
		MbaStreamValue *v = ac? b: a;
		const ut64 k = ac? x: y;
		mba_semi_materialize (v, nin, width);
		if (k == 1) {
			if (ac) {
				memcpy (a->rows + 1, v->rows + 1, count * sizeof (ut64));
			}
		} else {
			for (i = 1; i <= count; i++) {
				a->rows[i] = k * v->rows[i];
			}
		}
		a->rows[0] = (x * y) & mask;
	} else if (ac) {
		mba_semi_materialize (b, nin, width);
		memcpy (a->rows + 1, b->rows + 1, count * sizeof (ut64));
		a->rows[0] = (y + (op == '-'? 0 - x: x)) & mask;
	} else {
		mba_semi_materialize (a, nin, width);
		if (bc) {
			if (op == '-') {
				for (i = 1; i <= count; i++) {
					a->rows[i] = 0 - a->rows[i];
				}
			}
		} else {
			mba_semi_materialize (b, nin, width);
			if (op == '-') {
				for (i = 1; i <= count; i++) {
					a->rows[i] = b->rows[i] - a->rows[i];
				}
			} else {
				for (i = 1; i <= count; i++) {
					a->rows[i] += b->rows[i];
				}
			}
		}
		a->rows[0] = (y + (op == '-'? 0 - x: x)) & mask;
	}
	a->kind = MBA_STREAM_LINEAR;
	a->arity = nin;
	return true;
}

// A semi-linear form is also an exact sum of scaled bit-local words.
// Intern complete word-valued Boolean tables and combine their modular
// weights; materialize the per-bit normalized columns only at extraction.
// This replaces (rows * width) work per arithmetic token by sparse merging.
#define MBA_LAZY_ROWS (1U << MBA_SEMI_VARS)
#define MBA_LAZY_TABLES 1024
#define MBA_LAZY_WORDS (MBA_LAZY_TABLES / 64)
#define MBA_LAZY_META (1 + MBA_LAZY_TABLES + MBA_LAZY_WORDS)
#define MBA_LAZY_FRAME_MIN 64
#define MBA_LAZY_FRAME_WORK 2048

typedef struct {
	ut64 tables[MBA_LAZY_TABLES][MBA_LAZY_ROWS];
	ut16 heads[MBA_LAZY_TABLES], next[MBA_LAZY_TABLES];
	unsigned count;
	bool framed;
	unsigned scale_work;
} MbaLazyContext;

static ut16 mba_lazy_intern(MbaLazyContext *ctx, const ut64 *table) {
	// Four independent accumulators avoid the serial dependency of
	// a word-at-a-time hash. The hash is only a bucket selector:
	// complete table equality remains mandatory on every match.
	ut64 h0 = 0, h1 = 0, h2 = 0, h3 = 0;
	unsigned r;
	for (r = 0; r < MBA_LAZY_ROWS; r += 4) {
		h0 += table[r] * (0x9e3779b97f4a7c15ULL + r);
		h1 += table[r + 1] * (0xd1b54a32d192ed03ULL + r);
		h2 += table[r + 2] * (0x94d049bb133111ebULL + r);
		h3 += table[r + 3] * (0xbf58476d1ce4e5b9ULL + r);
	}
	ut64 h = h0 ^ ((h1 << 17) | (h1 >> 47)) ^ ((h2 << 31) | (h2 >> 33)) ^ ((h3 << 49) | (h3 >> 15));
	h ^= h >> 32;
	h *= 0x9e3779b97f4a7c15ULL;
	h ^= h >> 29;
	const unsigned slot = h & (MBA_LAZY_TABLES - 1);
	ut16 id;
	for (id = ctx->heads[slot]; id; id = ctx->next[id - 1]) {
		if (!memcmp (ctx->tables[id - 1], table, sizeof (ctx->tables[0]))) {
			return id;
		}
	}
	if (ctx->count == MBA_LAZY_TABLES) {
		return 0;
	}
	id = ++ctx->count;
	memcpy (ctx->tables[id - 1], table, sizeof (ctx->tables[0]));
	ctx->next[id - 1] = ctx->heads[slot];
	ctx->heads[slot] = id;
	return id;
}

static bool mba_lazy_form(MbaLazyContext *ctx, MbaStreamValue *v, ut64 mask) {
	if (v->kind != MBA_STREAM_BOOL) {
		if (v->kind == MBA_STREAM_CONST) {
			v->arity = 0;
			v->dense = false;
		}
		return true;
	}
	const ut64 first = v->rows[0];
	const bool flip = first > (mask >> 1);
	ut64 table[MBA_LAZY_ROWS];
	bool constant = true;
	unsigned r;
	for (r = 0; r < MBA_LAZY_ROWS; r++) {
		const ut64 x = v->rows[r & ((1U << v->arity) - 1)];
		constant &= x == first;
		table[r] = flip? x ^ mask: x;
	}
	if (constant) {
		v->kind = MBA_STREAM_CONST;
		v->rows[0] = first;
		v->arity = 0;
		v->dense = false;
		return true;
	}
	const ut16 id = mba_lazy_intern (ctx, table);
	if (!id) {
		return false;
	}
	// ~B == -1-B for the entire observed word, including carries.
	v->rows[0] = flip? mask: 0;
	v->rows[1] = id;
	v->rows[2] = flip? mask: 1;
	v->arity = 1; // one interned truth table
	v->dense = false;
	v->kind = MBA_STREAM_LINEAR;
	return true;
}

// Inline singleton forms dominate ordinary expressions. Promote larger
// sums to a direct table-indexed accumulator with a live-slot bitmap.
// Coefficients of inactive slots need not be initialized.
static inline ut64 *mba_lazy_bits(const MbaStreamValue *v) {
	return v->rows + 1 + MBA_LAZY_TABLES;
}

static void mba_lazy_promote(MbaStreamValue *v) {
	const unsigned id = v->rows[1] - 1;
	const ut64 c = v->rows[2];
	ut64 *bits = mba_lazy_bits (v);
	memset (bits, 0, MBA_LAZY_WORDS * sizeof (ut64));
	bits[id >> 6] = 1ULL << (id & 63);
	v->rows[1 + id] = c;
	v->dense = true;
	v->rows[MBA_LAZY_META] = v->rows[MBA_LAZY_META + 1] = 1;
}

static inline void mba_lazy_update(MbaStreamValue *v, unsigned id, ut64 c, ut64 mask) {
	ut64 *bits = mba_lazy_bits (v) + (id >> 6);
	const ut64 bit = 1ULL << (id & 63);
	ut64 *weight = &v->rows[1 + id];
	if (*bits & bit) {
		*weight = (*weight + c) & mask;
		if (!*weight) {
			*bits ^= bit;
			v->arity--;
		}
	} else if (c) {
		*weight = c;
		*bits |= bit;
		v->arity++;
	}
}

// An indexed form lives in a modular scale frame: actual coefficients
// are frame * stored coefficients. Scaling an entire sum is O(1).
// An odd frame is invertible over Z/2^width; incoming terms are mapped
// into its coordinates rather than visiting existing coefficients.
static inline ut64 mba_lazy_frame(const MbaStreamValue *v) {
	return v->dense? v->rows[MBA_LAZY_META]: 1;
}

static ut64 mba_lazy_inverse(MbaStreamValue *v, ut64 mask) {
	ut64 *cache = &v->rows[MBA_LAZY_META + 1];
	if (!*cache) {
		const ut64 odd = v->rows[MBA_LAZY_META];
		ut64 inv = 1;
		unsigned i;
		for (i = 0; i < 6; i++) {
			inv *= 2 - odd * inv;
		}
		*cache = inv & mask;
	}
	return *cache;
}

static void mba_lazy_scale_plain(MbaStreamValue *v, ut64 k, ut64 mask) {
	if (!v->dense) {
		v->rows[2] = (v->rows[2] * k) & mask;
		v->arity = !!v->rows[2];
		return;
	}
	unsigned w;
	for (w = 0; w < MBA_LAZY_WORDS; w++) {
		ut64 *bits = mba_lazy_bits (v) + w;
		ut64 live = *bits;
		while (live) {
			const unsigned j = r_bits_ctz64 (live);
			live &= live - 1;
			ut64 *weight = &v->rows[1 + 64 * w + j];
			*weight = (*weight * k) & mask;
			if (!*weight) {
				*bits ^= 1ULL << j;
				v->arity--;
			}
		}
	}
}

static void mba_lazy_scale_frame(MbaStreamValue *v, ut64 k, ut64 mask) {
	if (!v->dense) {
		v->rows[2] = (v->rows[2] * k) & mask;
		v->arity = !!v->rows[2];
		return;
	}
	const ut64 frame = (v->rows[MBA_LAZY_META] * k) & mask;
	v->rows[MBA_LAZY_META] = frame;
	v->rows[MBA_LAZY_META + 1] = frame == 1;
	if (!frame) {
		v->arity = 0;
	}
}

// Nonunit frames cannot be inverted. Defer their expansion across
// arbitrarily many scalar operations; materialize only before a join
// requiring independent coefficients (or a test for a constant).
static bool mba_lazy_normalize(MbaStreamValue *v, ut64 mask, int *budget) {
	if (v->kind != MBA_STREAM_LINEAR || !v->dense) {
		return true;
	}
	const ut64 frame = v->rows[MBA_LAZY_META];
	if (frame & 1) {
		return true;
	}
	if ((*budget -= v->arity) < 0) {
		return false;
	}
	mba_lazy_scale_plain (v, frame, mask);
	v->rows[MBA_LAZY_META] = v->rows[MBA_LAZY_META + 1] = 1;
	if (!v->arity) {
		v->kind = MBA_STREAM_CONST;
	}
	return true;
}

static inline void mba_lazy_swap(MbaStreamValue *a, MbaStreamValue *b) {
	const MbaStreamValue tmp = *a;
	*a = *b;
	*b = tmp;
}

static inline FUNC_ATTR_ALWAYS_INLINE bool mba_lazy_op_mode(MbaLazyContext *ctx, MbaStreamValue *a, MbaStreamValue *b, char op, unsigned nin, ut64 mask, int *budget, bool framed) {
	if (op == '&' || op == '|' || op == '^') {
		if ((framed && (!mba_lazy_normalize (a, mask, budget) || !mba_lazy_normalize (b, mask, budget)))
				|| a->kind == MBA_STREAM_LINEAR || b->kind == MBA_STREAM_LINEAR || (*budget -= 1U << nin) < 0) {
			return false;
		}
		mba_semi_bitwise (a, b, op, nin);
		return true;
	}
	if (!mba_lazy_form (ctx, a, mask) || !mba_lazy_form (ctx, b, mask)) {
		return false;
	}
	// A nonunit frame may have annihilated every stored coefficient.
	// Before combining two sums, recover their exact live support.
	if (framed && a->kind == MBA_STREAM_LINEAR && b->kind == MBA_STREAM_LINEAR
			&& (!mba_lazy_normalize (a, mask, budget) || !mba_lazy_normalize (b, mask, budget))) {
		return false;
	}
	const unsigned na = a->kind == MBA_STREAM_CONST? 0: a->arity;
	const unsigned nb = b->kind == MBA_STREAM_CONST? 0: b->arity;
	const ut64 x = a->rows[0], y = b->rows[0];
	if (op == '*') {
		if (na && nb) {
			return false;
		}
		const ut64 k = na? y: x;
		if (nb) {
			mba_lazy_swap (a, b);
		}
		bool frame = framed;
		if (!framed && k > 1 && na + nb >= MBA_LAZY_FRAME_MIN) {
			ctx->scale_work += na + nb;
			frame = ctx->framed = ctx->scale_work >= MBA_LAZY_FRAME_WORK;
		}
		if ((*budget -= frame || k == 1 || !k? 1: na + nb + 1) < 0) {
			return false;
		}
		if (!k) {
			a->arity = 0;
		} else if (k != 1 && (na || nb)) {
			if (frame) {
				mba_lazy_scale_frame (a, k, mask);
			} else {
				mba_lazy_scale_plain (a, k, mask);
			}
		}
		a->rows[0] = (x * y) & mask;
		a->kind = (na || nb) && a->arity? MBA_STREAM_LINEAR: MBA_STREAM_CONST;
		return true;
	}
	// Reuse the larger operand's storage rather than copying its prefix.
	// ESIL subtraction is b-a; swapping decides which side to negate.
	const bool swap = nb > na;
	if (swap) {
		mba_lazy_swap (a, b);
	}
	const unsigned large = swap? nb: na, small = swap? na: nb;
	const bool neglarge = op == '-' && !swap;
	const bool negsmall = op == '-' && swap;
	if ((*budget -= 1 + small + (!framed && neglarge? large: 0)) < 0) {
		return false;
	}
	const ut64 constant = (y + (op == '-'? 0 - x: x)) & mask;
	if (!large) {
		a->rows[0] = constant;
		a->kind = MBA_STREAM_CONST;
		return true;
	}
	if (neglarge) {
		if (framed) {
			mba_lazy_scale_frame (a, mask, mask);
		} else {
			mba_lazy_scale_plain (a, mask, mask);
			if (large >= MBA_LAZY_FRAME_MIN) {
				ctx->scale_work += large;
				ctx->framed = ctx->scale_work >= MBA_LAZY_FRAME_WORK;
			}
		}
	}
	if (small) {
		if (!a->dense && !b->dense && a->rows[1] == b->rows[1]) {
			const ut64 c = b->rows[2];
			a->rows[2] = (a->rows[2] + (negsmall? 0 - c: c)) & mask;
			a->arity = !!a->rows[2];
		} else {
			if (!a->dense) {
				mba_lazy_promote (a);
			}
			const ut64 ratio = framed? mba_lazy_inverse (a, mask) * mba_lazy_frame (b): 1;
			if (!b->dense) {
				const ut64 c = b->rows[2] * ratio;
				mba_lazy_update (a, b->rows[1] - 1, (negsmall? 0 - c: c) & mask, mask);
			} else {
				unsigned w;
				for (w = 0; w < MBA_LAZY_WORDS; w++) {
					ut64 live = mba_lazy_bits (b)[w];
					while (live) {
						const unsigned id = 64 * w + r_bits_ctz64 (live);
						live &= live - 1;
						const ut64 c = b->rows[1 + id] * ratio;
						mba_lazy_update (a, id, (negsmall? 0 - c: c) & mask, mask);
					}
				}
			}
		}
	}
	a->rows[0] = constant;
	a->kind = a->arity? MBA_STREAM_LINEAR: MBA_STREAM_CONST;
	return true;
}

// Keep the common indexed-accumulator loop specialized. Activate frames
// only after repeated large weighted operations would actually scan a
// substantial number of coefficients. No replay or answer cache is used.
static MBA_NOINLINE bool mba_lazy_framed_op(MbaLazyContext *ctx, MbaStreamValue *a, MbaStreamValue *b,
		char op, unsigned nin, ut64 mask, int *budget) {
	return mba_lazy_op_mode (ctx, a, b, op, nin, mask, budget, true);
}

static inline bool mba_lazy_op(MbaLazyContext *ctx, MbaStreamValue *a, MbaStreamValue *b,
		char op, unsigned nin, ut64 mask, int *budget) {
	if (ctx->framed) {
		return mba_lazy_framed_op (ctx, a, b, op, nin, mask, budget);
	}
	return mba_lazy_op_mode (ctx, a, b, op, nin, mask, budget, false);
}

// Solve scale*x == value modulo 2^width using the inverse of the odd part.
// If scale is even, the high unused bits are free; return a low representative.
static bool mba_semi_unscale(ut64 scale, ut64 value, ut64 mask, ut64 *result) {
	const unsigned shift = r_bits_ctz64 (scale);
	if (value & ((1ULL << shift) - 1)) {
		return false;
	}
	const ut64 odd = scale >> shift;
	ut64 inv = 1;
	int i;
	for (i = 0; i < 6; i++) {
		inv *= 2 - odd * inv;
	}
	*result = ((value >> shift) * inv) & (mask >> shift);
	return true;
}

// Recover a scaled masked/complemented variable without expanding its
// positive and negative columns into separate arithmetic terms.
static ut16 mba_semi_unary(MbaAlgebra *alg, const MbaStreamValue *v, unsigned width, unsigned atom) {
	const unsigned row = 1U << atom;
	ut64 scale = 0;
	unsigned bit;
	for (bit = 0; bit < width; bit++) {
		const ut64 q = alg->mask >> bit;
		const ut64 c = mba_semi_delta (v, v->rows, row, bit, width) & q;
		if (c) {
			scale = c > (q >> 1)? c | ~q: c;
			break;
		}
	}
	if (!scale) {
		return mba_number (alg, v->rows[0]);
	}
	ut16 best = 0;
	int sign;
	for (sign = 0; sign < 2; sign++, scale = 0 - scale) {
		ut64 live = 0, flip = 0, ambiguous = 0;
		unsigned bit;
		for (bit = 0; bit < width; bit++) {
			const ut64 q = alg->mask >> bit, c = mba_semi_delta (v, v->rows, row, bit, width) & q;
			const ut64 pos = scale & q, neg = (0 - scale) & q, m = 1ULL << bit;
			if (!c) {
				live |= pos? 0: m;
				continue;
			}
			if (c != pos && c != neg) {
				break;
			}
			live |= m;
			if (c == neg) {
				if (pos == neg) {
					ambiguous |= m;
				} else {
					flip |= m;
				}
			}
		}
		if (bit != width) {
			continue;
		}
		ut64 desired;
		const ut64 forced = live & ~ambiguous & (alg->mask >> r_bits_ctz64 (scale));
		if (mba_semi_unscale (scale, v->rows[0], alg->mask, &desired)
				&& !((desired ^ flip) & forced)) {
			flip = desired;
		}
		const ut64 offset = (v->rows[0] - scale * flip) & alg->mask;
		ut16 id = alg->atoms[atom];
		// A fixed one outside the live mask is OR, not a separate
		// AND followed by XOR. Ignore bits annihilated by the scale.
		flip &= alg->mask >> r_bits_ctz64 (scale);
		const bool set = !(live & flip);
		const ut64 kept = live | (set? flip: 0);
		if (kept != alg->mask) {
			id = mba_intern (alg, '&', id, mba_number (alg, kept), 0);
		}
		if (flip) {
			id = mba_intern (alg, set? '|': '^', id, mba_number (alg, flip), 0);
		}
		if ((scale & alg->mask) != 1) {
			id = mba_intern (alg, '*', id, mba_number (alg, scale), 0);
		}
		if (offset) {
			id = mba_intern (alg, '+', id, mba_number (alg, offset), 0);
		}
		if (id && (!best || alg->nodes[id].cost < alg->nodes[best].cost)) {
			best = id;
		}
	}
	return best;
}

// Two residue classes can share one unmasked affine part and a scaled
// masked or complemented variable. Match both polarities and compare cost.
static ut16 mba_semi_two(MbaAlgebra *alg, const MbaStreamValue *v, unsigned width, unsigned atom) {
	ut64 c[2] = {0}, masks[2] = {0}, ambiguous = 0;
	unsigned n = 0;
	const unsigned row = 1U << atom;
	unsigned bit;
	for (bit = 0; bit < width; bit++) {
		const ut64 q = alg->mask >> bit, d = mba_semi_delta (v, v->rows, row, bit, width) & q;
		unsigned j;
		for (j = 0; j < n; j++) {
			if (((c[j] ^ d) & q) == 0) {
				break;
			}
		}
		if (j == n) {
			if (n == 2) {
				return 0;
			}
			c[n++] = (d > (q >> 1)? d | ~q: d) & alg->mask;
		}
		masks[j] |= 1ULL << bit;
		if (n == 2 && !((c[0] ^ c[1]) & q)) {
			ambiguous |= 1ULL << bit;
		}
	}
	if (n != 2) {
		return 0;
	}
	ut16 best = 0;
	unsigned orient;
	for (orient = 0; orient < 2; orient++) {
		unsigned top;
		for (top = 0; top < 3; top++) {
			ut64 m = masks[orient ^ 1];
			ut64 u = c[orient], k = (c[orient ^ 1] - u) & alg->mask;
			const bool complemented = top != 0;
			if (complemented) {
				if (k & 1) {
					continue;
				}
				k = (0 - (k >> 1)) & alg->mask;
				if (top == 2) {
					k ^= (alg->mask >> 1) + 1;
				}
				u = (u - k) & alg->mask;
			}
			ut64 offset = v->rows[0] & alg->mask;
			if (complemented) {
				offset = (offset - k * m) & alg->mask;
				ut64 bits;
				for (bits = ambiguous; bits; bits &= bits - 1) {
					const ut64 bit = bits & (0 - bits);
					const ut64 adjustment = (k * bit * ((m & bit)? UT64_MAX: 1)) & alg->mask;
					if (adjustment == offset) {
						m ^= bit;
						offset = 0;
						break;
					}
				}
			}
			const ut16 x = alg->atoms[atom];
			ut16 id = u? u == 1? x: mba_intern (alg, '*', x, mba_number (alg, u), 0): 0;
			if (k) {
				ut16 term = mba_intern (alg, complemented? '^': '&', x, mba_number (alg, m), 0);
				if (k != 1) {
					term = mba_intern (alg, '*', term, mba_number (alg, k), 0);
				}
				id = id? mba_intern (alg, '+', id, term, 0): term;
			}
			if (offset || !id) {
				const ut16 f = mba_number (alg, offset);
				id = id? mba_intern (alg, '+', id, f, 0): f;
			}
			if (id && (!best || alg->nodes[id].cost < alg->nodes[best].cost)) {
				best = id;
			}
		}
	}
	return best;
}

// Recover one uniform Boolean table with Shannon cofactors. Test exact
// degenerate, equal and complementary cofactors before expanding two arms.
static ut16 mba_semi_truth(MbaAlgebra *alg, unsigned table, unsigned nin) {
	unsigned i;
	for (i = 0; i < nin && alg->nodes[alg->atoms[i]].op == 'i'; i++) {}
	if (i == nin && alg->mask == UT64_MAX) {
		MbaTruthMemo cache[256] = {0};
		return mba_truth_emit (alg, table, alg->atoms, nin, cache);
	}
	const unsigned all = (1U << (1U << nin)) - 1;
	if (!table || table == all) {
		return mba_number (alg, table? alg->mask: 0);
	}
	const unsigned half = 1U << (nin - 1), lowmask = (1U << half) - 1;
	const unsigned lo = table & lowmask, hi = table >> half;
	if (lo == hi) {
		return mba_semi_truth (alg, lo, nin - 1);
	}
	const ut16 x = alg->atoms[nin - 1];
	if (!lo && hi == lowmask) {
		return x;
	}
	if (lo == lowmask && !hi) {
		return mba_intern (alg, '^', x, mba_number (alg, alg->mask), 0);
	}
	if ((lo ^ hi) == lowmask) {
		return mba_intern (alg, '^', x, mba_semi_truth (alg, lo, nin - 1), 0);
	}
	if (!lo || hi == lowmask) {
		return mba_intern (alg, !lo? '&': '|', x, mba_semi_truth (alg, !lo? hi: lo, nin - 1), 0);
	}
	const ut16 nx = mba_intern (alg, '^', x, mba_number (alg, alg->mask), 0);
	if (!hi || lo == lowmask) {
		return mba_intern (alg, !hi? '&': '|', nx, mba_semi_truth (alg, !hi? lo: hi, nin - 1), 0);
	}
	const ut16 a = mba_intern (alg, '&', nx, mba_semi_truth (alg, lo, nin - 1), 0);
	const ut16 b = mba_intern (alg, '&', x, mba_semi_truth (alg, hi, nin - 1), 0);
	return mba_intern (alg, '|', a, b, 0);
}

static ut16 mba_semi_profile(MbaAlgebra *alg, const MbaStreamValue *v,
		unsigned nin, unsigned width, ut64 scale) {
	const unsigned rows = 1U << nin, all = (1U << rows) - 1;
	unsigned profile[64] = {0};
	ut64 base = 0, forced = 0, wild = 0;
	unsigned bit;
	for (bit = 0; bit < width; bit++) {
		const ut64 q = alg->mask >> bit, pos = scale & q, neg = (0 - scale) & q, m = 1ULL << bit;
		bool positive = false, negative = false;
		unsigned r;
		for (r = 1; r < rows; r++) {
			const ut64 d = mba_semi_delta (v, v->rows, r, bit, width) & q;
			if (!d) {
				continue;
			}
			if (d != pos && d != neg) {
				return 0;
			}
			profile[bit] |= 1U << r;
			positive |= d == pos;
			negative |= d == neg;
		}
		if (positive && negative && pos != neg) {
			return 0;
		}
		if (!pos) {
			wild |= m;
		} else if (pos != neg && profile[bit]) {
			forced |= m;
			base |= negative? m: 0;
		}
	}
	ut64 desired;
	if (mba_semi_unscale (scale, v->rows[0], alg->mask, &desired) && !((desired ^ base) & forced)) {
		base = desired;
	}
	const ut64 offset = (v->rows[0] - scale * base) & alg->mask;
	for (bit = 0; bit < width; bit++) {
		if (base & (1ULL << bit)) {
			profile[bit] ^= all;
		}
	}
	unsigned pattern[64], count = 0;
	ut64 masks[64] = {0};
	for (bit = 0; bit < width; bit++) {
		const ut64 m = 1ULL << bit;
		if (wild & m) {
			continue;
		}
		unsigned j;
		for (j = 0; j < count && pattern[j] != profile[bit]; j++) {}
		if (j == count) {
			pattern[count++] = profile[bit];
		}
		masks[j] |= m;
	}
	if (!count) {
		return mba_number (alg, v->rows[0]);
	}
	// If every varying bit uses a table or its complement, encode it
	// as a single masked XOR rather than disjoint Boolean expressions.
	unsigned first = 0;
	unsigned i;
	for (i = 0; i < count; i++) {
		if (pattern[i] && pattern[i] != all) {
			first = pattern[i];
			break;
		}
	}
	bool pair = first != 0;
	ut64 live = wild, flip = 0;
	for (i = 0; pair && i < count; i++) {
		if (pattern[i] == all) {
			flip |= masks[i];
		} else if (pattern[i] == first || pattern[i] == (first ^ all)) {
			live |= masks[i];
			flip |= pattern[i] == first? 0: masks[i];
		} else if (pattern[i]) {
			pair = false;
		}
	}
	ut16 id = 0;
	if (pair) {
		id = mba_semi_truth (alg, first, nin);
		const bool set = !(live & flip);
		const ut64 kept = live | (set? flip: 0);
		if (kept != alg->mask) {
			id = mba_intern (alg, '&', id, mba_number (alg, kept), 0);
		}
		if (flip) {
			id = mba_intern (alg, set? '|': '^', id, mba_number (alg, flip), 0);
		}
	} else {
		// Independent truth profiles occupy disjoint bit positions.
		masks[0] |= wild;
		unsigned i;
		for (i = 0; i < count; i++) {
			if (!pattern[i]) {
				continue;
			}
			ut16 term = pattern[i] == all? mba_number (alg, masks[i]): mba_semi_truth (alg, pattern[i], nin);
			if (pattern[i] != all && masks[i] != alg->mask) {
				term = mba_intern (alg, '&', term, mba_number (alg, masks[i]), 0);
			}
			id = id? mba_intern (alg, '|', id, term, 0): term;
		}
	}
	if (!id) {
		return 0;
	}
	if ((scale & alg->mask) != 1) {
		id = mba_intern (alg, '*', id, mba_number (alg, scale), 0);
	}
	if (offset) {
		id = mba_intern (alg, '+', id, mba_number (alg, offset), 0);
	}
	return id;
}

static ut16 mba_semi_scaled(MbaAlgebra *alg, const MbaStreamValue *v, unsigned nin, unsigned width) {
	ut64 scale = 0;
	unsigned bit;
	for (bit = 0; !scale && bit < width; bit++) {
		const ut64 q = alg->mask >> bit;
		unsigned r;
		for (r = 1; r < (1U << nin); r++) {
			const ut64 d = mba_semi_delta (v, v->rows, r, bit, width) & q;
			if (d) {
				scale = d > (q >> 1)? d | ~q: d;
				break;
			}
		}
	}
	if (!scale) {
		return mba_number (alg, v->rows[0]);
	}
	ut16 id = 0;
	MbaAlgebra original = *alg;
	unsigned sign;
	for (sign = 0; sign < 2; sign++, scale = 0 - scale) {
		MbaAlgebra trial = original;
		const ut16 next = mba_semi_profile (&trial, v, nin, width, scale);
		if (next && !trial.failed && (!id || trial.nodes[next].cost < alg->nodes[id].cost)) {
			*alg = trial;
			id = next;
		}
	}
	return id;
}

// If every column has the bit-zero coefficients modulo its own
// precision, a single subset transform recovers the full-word form.
// Two distinct nonzero bit-zero deltas rule out any single-scale profile.
static bool mba_semi_uniform(MbaAlgebra *alg, const MbaStreamValue *v, unsigned nin,
		unsigned width, MbaForm *p, bool *multiple) {
	const unsigned rows = 1U << nin;
	ut64 d[1 << MBA_SEMI_VARS] = {0}, scale = 0;
	unsigned r;
	for (r = 1; r < rows; r++) {
		const ut64 c = mba_semi_delta (v, v->rows, r, 0, width) & alg->mask;
		d[r] = c;
		if (c) {
			*multiple |= scale && scale != c;
			scale = c;
		}
		unsigned bit;
		for (bit = 1; bit < width; bit++) {
			const ut64 q = alg->mask >> bit;
			if ((c ^ mba_semi_delta (v, v->rows, r, bit, width)) & q) {
				return false;
			}
		}
	}
	unsigned i;
	for (i = 1; i < rows; i *= 2) {
		for (r = 0; r < rows; r++) {
			if (r & i) {
				d[r] -= d[r ^ i];
			}
		}
	}
	for (r = 1; r < rows; r++) {
		mba_accumulate (alg, p, (MbaTerm){ r, alg->mask, d[r] });
	}
	return true;
}

// Invert each bit's normalized signature. Coefficients on bit b are only
// defined modulo 2^(width-b), so join compatible residues across bit positions.
static ut16 mba_semi_extract(MbaAlgebra *alg, const MbaStreamValue *v, unsigned nin, unsigned width) {
	if (v->kind == MBA_STREAM_CONST || !nin) {
		return mba_number (alg, v->rows[0]);
	}
	// Syntactic inputs can disappear after cancellation. Detect effective
	// unary support from the complete normalized signatures.
	unsigned atom;
	for (atom = 0; atom < nin; atom++) {
		bool unary = true;
		unsigned r;
		for (r = 1; unary && r < (1U << nin); r++) {
			const unsigned ref = r & (1U << atom);
			if (r == ref) {
				continue;
			}
			unsigned bit;
			for (bit = 0; bit < width; bit++) {
				const ut64 q = alg->mask >> bit;
				if ((mba_semi_delta (v, v->rows, r, bit, width)
						^ mba_semi_delta (v, v->rows, ref, bit, width)) & q) {
					unary = false;
					break;
				}
			}
		}
		if (unary) {
			ut16 id = mba_semi_unary (alg, v, width, atom);
			if (!id) {
				id = mba_semi_two (alg, v, width, atom);
			}
			if (id) {
				return id;
			}
			break;
		}
	}
	MbaForm p = { .constant = v->rows[0] & alg->mask };
	bool multiple = false;
	const bool uniform = mba_semi_uniform (alg, v, nin, width, &p, &multiple);
	MbaAlgebra scaled_alg = *alg;
	const ut16 scaled = uniform && multiple? 0: mba_semi_scaled (&scaled_alg, v, nin, width);
	const unsigned rows = 1U << nin;
	unsigned bit;
	for (bit = 0; !uniform && bit < width; bit++) {
		const ut64 q = alg->mask >> bit, m = 1ULL << bit;
		ut64 d[1 << MBA_SEMI_VARS] = {0};
		unsigned r;
		for (r = 1; r < rows; r++) {
			d[r] = mba_semi_delta (v, v->rows, r, bit, width);
		}
		unsigned i;
		for (i = 1; i < rows; i *= 2) {
			unsigned r;
			for (r = 0; r < rows; r++) {
				if (r & i) {
					d[r] -= d[r ^ i];
				}
			}
		}
		for (r = 1; r < rows; r++) {
			const ut64 c = d[r] & q;
			if (!c) {
				continue;
			}
			unsigned j;
			for (j = 0; j < p.count; j++) {
				MbaTerm *term = &alg->terms[j];
				if (term->factors == r && !((term->coefficient ^ c) & q)) {
					term->mask |= m;
					break;
				}
			}
			if (j == p.count) {
				if (p.count == MBA_TERMS) {
					if (scaled) {
						*alg = scaled_alg;
					}
					return scaled;
				}
				alg->terms[p.count++] = (MbaTerm){ r, m, (c > (q >> 1)? c | ~q: c) & alg->mask };
			}
		}
	}
	unsigned i;
	for (i = 0; i < p.count; i++) {
		MbaTerm *t = &alg->terms[i];
		// Extra high bits are irrelevant when their scaled contribution wraps to zero.
		t->mask |= alg->mask & ~(alg->mask >> r_bits_ctz64 (t->coefficient));
	}
	ut16 id = mba_extract (alg, &p, 0);
	if (!alg->failed) {
		ut16 direct = 0;
		unsigned i;
		for (i = 0; i < p.count; i++) {
			const MbaTerm t = alg->terms[i];
			ut16 node = mba_word_term (alg, t);
			if (t.coefficient != 1) {
				node = mba_intern (alg, '*', node, mba_number (alg, t.coefficient), 0);
			}
			direct = direct? mba_intern (alg, '+', direct, node, 0): node;
		}
		if (p.constant || !direct) {
			const ut16 c = mba_number (alg, p.constant);
			direct = direct? mba_intern (alg, '+', direct, c, 0): c;
		}
		if (direct && (!id || alg->nodes[direct].cost < alg->nodes[id].cost)) {
			id = direct;
		}
	}
	if (id && !alg->failed) {
		id = mba_uniform_extract (alg, &p, id);
	}
	if (scaled && (!id || alg->failed || scaled_alg.nodes[scaled].cost < alg->nodes[id].cost)) {
		*alg = scaled_alg;
		return scaled;
	}
	return id;
}

static void mba_lazy_materialize(ut64 *dense, const ut64 *table, ut64 c, unsigned rows, unsigned width) {
	const ut64 base = table[0];
	dense[0] += c * base;
	unsigned r;
	for (r = 1; r < rows; r++) {
		ut64 pos = table[r] & ~base, neg = base & ~table[r];
		ut64 *dst = &dense[1 + (r - 1) * width];
		while (pos) {
			dst[r_bits_ctz64 (pos)] += c;
			pos &= pos - 1;
		}
		while (neg) {
			dst[r_bits_ctz64 (neg)] -= c;
			neg &= neg - 1;
		}
	}
}

static MBA_NOINLINE ut16 mba_lazy_extract(MbaAlgebra *alg, const MbaStreamValue *v,
		unsigned nin, unsigned width, const MbaLazyContext *ctx) {
	if (v->kind != MBA_STREAM_LINEAR) {
		MbaStreamValue value = *v;
		value.arity = nin;
		return mba_semi_extract (alg, &value, nin, width);
	}
	ut64 dense[1 + (MBA_LAZY_ROWS - 1) * 64] = {v->rows[0]};
	const unsigned rows = 1U << nin;
	if (!v->dense) {
		mba_lazy_materialize (dense, ctx->tables[v->rows[1] - 1], v->rows[2], rows, width);
	} else {
		unsigned w;
		for (w = 0; w < MBA_LAZY_WORDS; w++) {
			ut64 live = mba_lazy_bits (v)[w];
			while (live) {
				const unsigned id = 64 * w + r_bits_ctz64 (live);
				live &= live - 1;
				const ut64 c = v->rows[1 + id] * mba_lazy_frame (v) & alg->mask;
				if (c) {
					mba_lazy_materialize (dense, ctx->tables[id], c, rows, width);
				}
			}
		}
	}
	dense[0] &= alg->mask;
	MbaStreamValue value = { .rows = dense, .kind = MBA_STREAM_LINEAR, .arity = nin };
	return mba_semi_extract (alg, &value, nin, width);
}

// Evaluate a semantic dependency cone, not the original instruction's
// temporary registers or a flattened tree. Reverse arithmetic weights
// reach only constants and bit-local words; work in the modular word ring.
static ut16 mba_dag_semilinear(MbaAlgebra *alg, const MbaState *state, ut16 root, MbaTerm *terms) {
	bool live[MBA_NODES] = {0};
	bool island[MBA_NODES] = {0};
	int prefix = 0;
	ut8 kind[MBA_NODES];
	unsigned nin = 0;
	bool masked = false;
	live[root] = true;
	// A node's local operator determines its semantic class. Validate edges
	// during the reverse dependency walk, before allocating truth tables.
	int i;
	for (i = root; i > 0; i--) {
		if (!live[i]) {
			continue;
		}
		const MbaNode *n = &state->nodes[i];
		if (n->op == 'n') {
			kind[i] = MBA_STREAM_CONST;
			continue; // Folded constants have no semantic dependencies.
		}
		if (n->op == 'i' || island[i]) {
			if (++nin > MBA_SEMI_VARS) {
				return 0;
			}
			kind[i] = MBA_STREAM_BOOL;
			continue;
		}
		if (!n->a || !n->b) {
			return 0;
		}
		const MbaNode *a = &state->nodes[n->a], *b = &state->nodes[n->b];
		switch (n->op) {
		case '&': case '|': case '^': {
			// Cut only materialized words. The outer identity holds for
			// arbitrary values, including carries from the original producer.
			ut16 child = n->a;
			int side;
			for (side = 0; side < 2; side++, child = n->b) {
				if (!strchr ("ni&|^", state->nodes[child].op)) {
					if (!(state->writes[child] & MBA_TEMPORARY) || state->nodes[child].cost != 1) {
						return 0;
					}
					island[child] = true;
					prefix = R_MAX (prefix, child);
				}
			}
			masked |= (a->op == 'n' && (a->literal & state->mask) && (a->literal & state->mask) != state->mask)
				|| (b->op == 'n' && (b->literal & state->mask) && (b->literal & state->mask) != state->mask);
			kind[i] = MBA_STREAM_BOOL;
			break;
		}
		case '*':
			if (a->op != 'n' && b->op != 'n') {
				return 0;
			}
			kind[i] = MBA_STREAM_LINEAR;
			break;
		case '<':
			if (a->op != 'n' || a->literal >= 64) {
				return 0;
			}
			kind[i] = MBA_STREAM_LINEAR;
			break;
		case '+': case '-':
			kind[i] = MBA_STREAM_LINEAR;
			break;
		default:
			return 0;
		}
		live[n->a] = live[n->b] = true;
	}
	// Unmasked uniform forms already have the packed linear solver.
	if (!masked || !nin) {
		return 0;
	}
	mba_alg_init (alg, terms, state->mask, state->budget, false);
	if (prefix) {
		memcpy (alg->nodes + 1, state->nodes + 1, prefix * sizeof (MbaNode));
		alg->nnodes = prefix + 1;
	}
	const unsigned rows = 1U << nin, width = state->bits;
	ut64 values[MBA_NODES][1 << MBA_SEMI_VARS];
	unsigned atom = 0;
	for (i = 1; i <= root; i++) {
		if (!live[i] || kind[i] == MBA_STREAM_LINEAR) {
			continue;
		}
		const MbaNode *n = &state->nodes[i];
		if (kind[i] == MBA_STREAM_CONST) {
			unsigned r;
			for (r = 0; r < rows; r++) {
				values[i][r] = n->literal & state->mask;
			}
		} else if (n->op == 'i' || island[i]) {
			if (i <= prefix) {
				alg->atoms[alg->natoms++] = i;
			} else {
				alg->atoms[alg->natoms++] = alg->nnodes;
				alg->nodes[alg->nnodes++] = *n;
			}
			unsigned r;
			for (r = 0; r < rows; r++) {
				values[i][r] = (r & (1U << atom))? state->mask: 0;
			}
			atom++;
		} else {
			unsigned r;
			for (r = 0; r < rows; r++) {
				mba_eval (n->op, values[n->a][r], values[n->b][r], &values[i][r]);
			}
		}
	}
	ut64 weight[MBA_NODES] = {0};
	ut64 signature[1 + ((1U << MBA_SEMI_VARS) - 1) * 64] = {0};
	weight[root] = 1;
	for (i = root; i > 0; i--) {
		const ut64 w = weight[i] & state->mask;
		if (!live[i] || !w) {
			continue;
		}
		const MbaNode *n = &state->nodes[i];
		if (kind[i] == MBA_STREAM_CONST) {
			signature[0] += w * values[i][0];
		} else if (kind[i] == MBA_STREAM_BOOL) {
			const ut64 zero = values[i][0];
			signature[0] += w * zero;
			unsigned r;
			for (r = 1; r < rows; r++) {
				ut64 diff = values[i][r] ^ zero;
				while (diff) {
					const unsigned bit = r_bits_ctz64 (diff);
					signature[1 + (r - 1) * width + bit] += (zero & (1ULL << bit))? 0 - w: w;
					diff &= diff - 1;
				}
			}
		} else if (n->op == '+') {
			weight[n->a] += w;
			weight[n->b] += w;
		} else if (n->op == '-') {
			weight[n->a] -= w;
			weight[n->b] += w;
		} else if (n->op == '<') {
			weight[n->b] += w << state->nodes[n->a].literal;
		} else if (kind[n->a] == MBA_STREAM_CONST) {
			weight[n->b] += w * values[n->a][0];
		} else {
			weight[n->a] += w * values[n->b][0];
		}
	}
	MbaStreamValue value = { .rows = signature, .kind = MBA_STREAM_LINEAR, .arity = nin };
	signature[0] &= state->mask;
	return mba_semi_extract (alg, &value, nin, width);
}

// Repeated constants and register spellings dominate large symbolic
// streams. A tiny local cache remembers exact immutable token spans.
typedef struct {
	const char *text;
	size_t length;
	ut64 value;
} MbaLexeme;

static inline MbaLexeme *mba_lexeme(MbaLexeme *cache, RStrs token, size_t length) {
	const unsigned h = (ut8)token.a[0] * 31U + (ut8)token.a[length - 1] * 7U
		+ (ut8)token.a[length / 2] + length * 13U;
	return &cache[h & 63];
}

static inline bool mba_lexeme_matches(const MbaLexeme *entry, RStrs token, size_t length) {
	return entry->length == length && !memcmp (entry->text, token.a, length);
}

// A run of literal scalar factors has no intervening observation of the
// word. Combine the entire run before touching the symbolic coefficients.
// Token and work bounds still account for every consumed operation.
static MBA_NOINLINE bool mba_scale_run(RStrs *input, MbaLexeme *lexemes, ut64 *scale,
		ut64 mask, int *steps, int *ops, int *budget) {
	while (input->a < input->b) {
		const char *p = input->a;
		if ((*p < '0' || *p > '9') && *p != '-') {
			break;
		}
		const char *end = mba_token_end (p, input->b);
		if (input->b - end < 3 || end[1] != '*' || end[2] != ',') {
			break;
		}
		const RStrs token = r_strs_new (p, end);
		const size_t len = end - p;
		if (!len) {
			break;
		}
		ut64 literal;
		MbaLexeme *entry = mba_lexeme (lexemes, token, len);
		if (mba_lexeme_matches (entry, token, len)) {
			literal = entry->value;
		} else {
			if (!mba_parse_number (token, &literal)) {
				break;
			}
			literal &= mask;
			*entry = (MbaLexeme){ token.a, len, literal };
		}
		if ((*steps += 2) > 32768 || --*budget < 0) {
			return false;
		}
		++*ops;
		*scale = (*scale * literal) & mask;
		input->a = end + 3;
	}
	return true;
}

static RStrBuf *mba_stream_kind(const MbaState *state, const RRegItem *target, const char *expr, const char *reg, MbaStreamKind mode, MbaStreamValue *stack, int capacity, MbaStreamKind *retry, MbaLazyContext *lazy_ctx) {
	if (state->zero_extend || (target->size != 32 && target->size != 64)) {
		return NULL;
	}
	// No mutation of the caller's graph or register discovery order on failure.
	MbaState scratch;
	mba_state_init (&scratch, state->gprs);
	scratch.bits = target->size;
	scratch.mask = state->mask;
	scratch.pure = true;
	MbaTerm terms[MBA_TERMS];
	MbaAlgebra alg;
	mba_alg_init (&alg, terms, state->mask, MBA_PRODUCTS, false);
	const bool polynomial = mode == MBA_STREAM_POLY;
	const bool lazy = mode == MBA_STREAM_LAZY;
	const bool semi = mode == MBA_STREAM_MASKED || lazy;
	const bool dag = mode == MBA_STREAM_DAG;
	const bool wordpoly = mode == MBA_STREAM_WORDPOLY;
	const bool hybrid = mode == MBA_STREAM_HYBRID;
	bool masked = false, recovered = false;
	MbaReg *inputs[MBA_PACKED_INPUTS];
	MbaLexeme lexemes[64] = {0};
	const size_t reglen = strlen (reg);
	static const ut64 word_columns[4][16] = {
		{0, UT64_MAX, 0, UT64_MAX, 0, UT64_MAX, 0, UT64_MAX, 0, UT64_MAX, 0, UT64_MAX, 0, UT64_MAX, 0, UT64_MAX},
		{0, 0, UT64_MAX, UT64_MAX, 0, 0, UT64_MAX, UT64_MAX, 0, 0, UT64_MAX, UT64_MAX, 0, 0, UT64_MAX, UT64_MAX},
		{0, 0, 0, 0, UT64_MAX, UT64_MAX, UT64_MAX, UT64_MAX, 0, 0, 0, 0, UT64_MAX, UT64_MAX, UT64_MAX, UT64_MAX},
		{0, 0, 0, 0, 0, 0, 0, 0, UT64_MAX, UT64_MAX, UT64_MAX, UT64_MAX, UT64_MAX, UT64_MAX, UT64_MAX, UT64_MAX}
	};
	static const ut64 columns[] = {
		0xaaaaaaaaaaaaaaaaULL, 0xccccccccccccccccULL, 0xf0f0f0f0f0f0f0f0ULL,
		0xff00ff00ff00ff00ULL, 0xffff0000ffff0000ULL, 0xffffffff00000000ULL
	};
	int depth = 0, nin = 0, ops = 0, steps = 0, budget = semi? MBA_SEMI_BUDGET: hybrid? 262144: 65536;
	RStrs input = r_strs_from (expr);
	while (!r_strs_empty (input)) {
		if (++steps > (semi? 32768: 8192)) {
			return NULL;
		}
		const char *start = input.a;
		input.a = mba_token_end (start, input.b);
		const RStrs token = r_strs_new (start, input.a);
		input.a += input.a < input.b;
		if (r_strs_empty (token)) {
			return NULL;
		}
		const char ch = *token.a;
		const size_t len = r_strs_len (token);
		if (ch >= 'a' && ch <= 'z') {
			// The only write may be to the requested register, at the end.
			if (input.b - input.a == 1 && *input.a == '='
					&& len == reglen && !memcmp (token.a, reg, len)) {
				if (depth != 1) {
					return NULL;
				}
				break;
			}
			if (depth == capacity) {
				return NULL;
			}
			MbaLexeme *entry = mba_lexeme (lexemes, token, len);
			int j;
			MbaReg *slot;
			if (mba_lexeme_matches (entry, token, len)) {
				j = entry->value;
				slot = inputs[j];
			} else {
				slot = mba_reg (&scratch, token);
				if (!slot || slot->item->type != R_REG_TYPE_GPR || slot->item->size != target->size || slot->item->offset % 8) {
					return NULL;
				}
				for (j = 0; j < nin && inputs[j] != slot; j++) {}
				if (j == nin) {
					if (nin == ((polynomial || wordpoly)? 2: semi? MBA_SEMI_VARS: hybrid? MBA_HYBRID_INPUTS: MBA_PACKED_INPUTS)) {
						return NULL;
					}
					inputs[nin++] = slot;
				}
				*entry = (MbaLexeme){ token.a, len, j };
			}
			MbaStreamValue *v = &stack[depth++];
			if (dag) {
				if (!slot->initial) {
					if (alg.nnodes == MBA_NODES) {
						return NULL;
					}
					slot->initial = alg.nnodes++;
					alg.nodes[slot->initial] = (MbaNode){ .op = 'i', .input = slot->item->name };
				}
				v->rows[0] = slot->initial;
			} else if (polynomial) {
				v->kind = MBA_STREAM_POLY;
				v->degree[0] = j == 0;
				v->degree[1] = j == 1;
				v->dense = false;
				v->rows[0] = 1;
			} else {
				v->kind = MBA_STREAM_BOOL;
				if (semi) {
					v->arity = nin;
					if (state->mask == UT64_MAX) {
						memcpy (v->rows, word_columns[j], (1U << nin) * sizeof (ut64));
					} else {
						unsigned r;
						for (r = 0; r < (1U << nin); r++) {
							v->rows[r] = word_columns[j][r] & state->mask;
						}
					}
				} else {
					v->rows[0] = columns[j];
				}
			}
			continue;
		}
		if ((ch >= '0' && ch <= '9') || (ch == '-' && len == 2 && token.a[1] == '1')) {
			if (depth == capacity) {
				return NULL;
			}
			ut64 literal;
			MbaLexeme *entry = mba_lexeme (lexemes, token, len);
			if (mba_lexeme_matches (entry, token, len)) {
				literal = entry->value;
			} else {
				if (!mba_parse_number (token, &literal)) {
					return NULL;
				}
				literal &= state->mask;
				*entry = (MbaLexeme){ token.a, len, literal };
			}
			masked |= dag && literal && literal != state->mask;
			stack[depth].kind = MBA_STREAM_CONST;
			stack[depth++].rows[0] = dag? mba_number (&alg, literal): literal;
			continue;
		}
		if (depth < 2 || len != 1 || !mba_arithmetic (ch)) {
			return NULL;
		}
		MbaStreamValue *b = &stack[--depth], *a = &stack[depth - 1];
		const ut64 x = a->rows[0], y = b->rows[0];
		ops++;
		if (dag) {
			ut64 folded;
			if (alg.nodes[x].op == 'n' && alg.nodes[y].op == 'n'
					&& mba_eval (ch, alg.nodes[x].literal, alg.nodes[y].literal, &folded)) {
				a->rows[0] = mba_number (&alg, folded);
			} else {
				a->rows[0] = mba_intern (&alg, ch, x, y, 0);
			}
			if (alg.failed) {
				return NULL;
			}
			continue;
		}
		if (a->kind == MBA_STREAM_CONST && b->kind == MBA_STREAM_CONST) {
			if (!mba_eval (ch, x, y, &a->rows[0])) {
				return NULL;
			}
			a->rows[0] &= state->mask;
			continue;
		}
		if (semi) {
			if (lazy && ch == '*' && lazy_ctx->framed && ((*input.a >= '0' && *input.a <= '9') || *input.a == '-')) {
				MbaStreamValue *form = a->kind == MBA_STREAM_CONST? b: a;
				MbaStreamValue *factor = form == a? b: a;
				if (form->kind == MBA_STREAM_LINEAR && form->dense && form->arity >= MBA_LAZY_FRAME_MIN
						&& factor->kind == MBA_STREAM_CONST
						&& !mba_scale_run (&input, lexemes, factor->rows, state->mask, &steps, &ops, &budget)) {
					return NULL;
				}
			}
			if (!(lazy? mba_lazy_op (lazy_ctx, a, b, ch, nin, state->mask, &budget):
				mba_semi_op (a, b, ch, nin, target->size, state->mask, &budget))) {
				return NULL;
			}
			// A Boolean result can feed the next table operation directly.
			// Stop at a linear form: its frame may need normalization.
			while (depth > 1 && a->kind == MBA_STREAM_BOOL && a[-1].kind != MBA_STREAM_LINEAR
					&& input.b - input.a >= 2 && input.a[1] == ',') {
				const char op = *input.a;
				if (op != '&' && op != '|' && op != '^') {
					break;
				}
				if (++steps > 32768 || (budget -= 1U << nin) < 0) {
					return NULL;
				}
				mba_semi_bitwise (a - 1, a, op, nin);
				a--;
				depth--;
				input.a += 2;
				ops++;
			}
			continue;
		}
		if (ch == '&' || ch == '|' || ch == '^') {
			if (hybrid) {
				mba_hybrid_boolean (a, nin, state->mask);
				mba_hybrid_boolean (b, nin, state->mask);
			}
			if (a->kind == MBA_STREAM_LINEAR) {
				recovered |= mba_linear_boolean (a, state->mask);
			}
			if (b->kind == MBA_STREAM_LINEAR) {
				recovered |= mba_linear_boolean (b, state->mask);
			}
			if (retry && (a->kind == MBA_STREAM_LINEAR || b->kind == MBA_STREAM_LINEAR)) {
				*retry = MBA_STREAM_DAG;
			}
			if (polynomial || a->kind == MBA_STREAM_WORDPOLY || b->kind == MBA_STREAM_WORDPOLY
					|| a->kind == MBA_STREAM_HYBRID || b->kind == MBA_STREAM_HYBRID
					|| a->kind == MBA_STREAM_LINEAR || b->kind == MBA_STREAM_LINEAR
					|| (a->kind == MBA_STREAM_CONST && x && x != state->mask)
					|| (b->kind == MBA_STREAM_CONST && y && y != state->mask)) {
				return NULL;
			}
			const ut64 lhs = a->kind == MBA_STREAM_BOOL? a->rows[0]: x? UT64_MAX: 0;
			const ut64 rhs = b->kind == MBA_STREAM_BOOL? b->rows[0]: y? UT64_MAX: 0;
			mba_eval (ch, lhs, rhs, &a->rows[0]);
			a->kind = MBA_STREAM_BOOL;
			continue;
		}
		if (hybrid) {
			if (!mba_hybrid_op (a, b, ch, nin, state->mask, &budget)) {
				return NULL;
			}
			continue;
		}
		if (wordpoly) {
			if (!mba_wordpoly_op (a, b, ch, state->mask, &budget)) {
				return NULL;
			}
			continue;
		}
		if (polynomial) {
			if (!mba_poly_op (a, b, ch, &budget)) {
				return NULL;
			}
			continue;
		}
		if (ch == '*' && a->kind != MBA_STREAM_CONST && b->kind != MBA_STREAM_CONST) {
			if (retry) {
				*retry = nin <= 2? MBA_STREAM_WORDPOLY: MBA_STREAM_HYBRID;
			}
			return NULL;
		}
		mba_linear_op (a, b, ch, nin, state->mask);
	}
	if (!r_strs_equals_str (input, "=") || depth != 1 || ops < 2) {
		return NULL;
	}
	if (dag) {
		// Repeated subexpressions share one definition even when their
		// expanded trees would overflow the instruction replay budget.
		if (alg.failed) {
			return NULL;
		}
		scratch.nnodes = alg.nnodes;
		scratch.budget = MBA_PRODUCTS;
		memcpy (scratch.nodes, alg.nodes, alg.nnodes * sizeof (MbaNode));
		bool live[MBA_NODES];
		memset (live, 1, scratch.nnodes * sizeof (bool));
		return mba_solve (&scratch, live, stack[0].rows[0], nin, R_MIN (ops, UT8_MAX), false, reg, false, masked);
	}
	if (hybrid) {
		ut16 id = mba_hybrid_extract (&alg, &stack[0], inputs, nin);
		if (!id || alg.failed || alg.nodes[id].cost >= ops || alg.nodes[id].cost == UT8_MAX) {
			return NULL;
		}
		id = mba_finish_root (&alg, id);
		RStrBuf *out = r_strbuf_new (NULL);
		if (out && mba_emit (alg.nodes, id, out, reg, false)) {
			return out;
		}
		r_strbuf_free (out);
		return NULL;
	}
	ut64 coef[MBA_POLY_SIDE * MBA_POLY_SIDE] = {0};
	const unsigned rows = 1U << nin;
	if (wordpoly) {
		mba_wordpoly_form (&stack[0], state->mask);
		unsigned i;
		for (i = 4; i < MBA_WORDPOLY_COEFS; i++) {
			if (stack[0].rows[i]) {
				return NULL;
			}
		}
		memcpy (coef, stack[0].rows, 4 * sizeof (ut64));
	} else if (polynomial && stack[0].kind == MBA_STREAM_POLY) {
		const unsigned dx = stack[0].degree[0], dy = stack[0].degree[1];
		// T[n][k] = Delta^k(x^n) at zero = k! S(n,k). This transform
		// computes all Newton coefficients without modular division.
		// Higher coefficients vanish iff the word polynomial is affine on
		// every integer input, not merely on the evaluated sample points.
		ut64 t[MBA_POLY_SIDE][MBA_POLY_SIDE] = {{1}};
		unsigned n;
		for (n = 1; n <= R_MAX (dx, dy); n++) {
			unsigned k;
			for (k = 1; k <= n; k++) {
				t[n][k] = k * (t[n - 1][k] + t[n - 1][k - 1]);
			}
		}
		ut64 tmp[MBA_POLY_SIDE][MBA_POLY_SIDE] = {{0}};
		unsigned y;
		for (y = 0; y <= dy; y++) {
			unsigned x;
			for (x = 0; x <= dx; x++) {
				const ut64 c = mba_poly_at (&stack[0], x, y);
				unsigned k;
				for (k = 0; c && k <= x; k++) {
					tmp[y][k] += c * t[x][k];
				}
			}
		}
		for (y = 0; y <= dy; y++) {
			unsigned x;
			for (x = 0; x <= dx; x++) {
				unsigned k;
				for (k = 0; tmp[y][x] && k <= y; k++) {
					coef[k * MBA_POLY_SIDE + x] += tmp[y][x] * t[y][k];
				}
			}
		}
		for (y = 0; y <= dy; y++) {
			unsigned x;
			for (x = 0; x <= dx; x++) {
				if (x + y > 1 && (coef[y * MBA_POLY_SIDE + x] & state->mask)) {
					return NULL;
				}
			}
		}
	} else if (polynomial || semi) {
		coef[0] = stack[0].rows[0];
	} else {
		unsigned row;
		for (row = 0; row < rows; row++) {
			coef[row] = mba_stream_row (&stack[0], row, stack[0].rows[0]);
		}
		// Invert the signature over the subset lattice. Each nonconstant AND
		// basis element contributes minus one on its selected columns.
		unsigned i;
		for (i = 1; i < rows; i *= 2) {
			unsigned j;
			for (j = 0; j < rows; j++) {
				if (j & i) {
					coef[j] -= coef[j ^ i];
				}
			}
		}
	}
	int i;
	for (i = 0; i < nin; i++) {
		alg.atoms[alg.natoms++] = alg.nnodes;
		alg.nodes[alg.nnodes++] = (MbaNode){ .op = 'i', .input = inputs[i]->item->name };
	}
	MbaForm p = { .constant = coef[0] & alg.mask };
	if (polynomial) {
		if (nin > 0) {
			mba_accumulate (&alg, &p, (MbaTerm){ 1, alg.mask, coef[1] });
		}
		if (nin > 1) {
			mba_accumulate (&alg, &p, (MbaTerm){ 2, alg.mask, coef[MBA_POLY_SIDE] });
		}
	} else if (wordpoly) {
		unsigned i;
		for (i = 1; i < rows; i++) {
			mba_accumulate (&alg, &p, (MbaTerm){ i, alg.mask, coef[i] });
		}
	} else if (!semi) {
		unsigned i;
		for (i = 1; i < rows; i++) {
			mba_accumulate (&alg, &p, (MbaTerm){ i, alg.mask, 0 - coef[i] });
		}
	}
	ut16 id = lazy? mba_lazy_extract (&alg, &stack[0], nin, target->size, lazy_ctx):
		semi? mba_semi_extract (&alg, &stack[0], nin, target->size): mba_extract (&alg, &p, 0);
	if (!polynomial && !semi && !wordpoly && id && !alg.failed) {
		if (recovered) {
			id = mba_affine_pair (&alg, &p, id);
			id = mba_grouped_extract (&alg, &p, id);
		}
		id = mba_uniform_extract (&alg, &p, id);
	}
	if (wordpoly && nin == 2 && !alg.failed) {
		id = mba_wordpoly_extract (&alg, coef, alg.atoms[0], alg.atoms[1], id);
	}
	if (polynomial && !alg.failed) {
		// Modular coefficients need not be represented as signed magnitudes.
		// Compare a direct affine result to the factored normal form.
		ut16 direct = 0;
		int i;
		for (i = 0; i < nin; i++) {
			const ut64 c = coef[i? MBA_POLY_SIDE: 1] & alg.mask;
			if (!c) {
				continue;
			}
			ut16 term = alg.atoms[i];
			if (c != 1) {
				term = mba_intern (&alg, '*', term, mba_number (&alg, c), 0);
			}
			direct = direct? mba_intern (&alg, '+', direct, term, 0): term;
		}
		if (p.constant || !direct) {
			const ut16 c = mba_number (&alg, p.constant);
			direct = direct? mba_intern (&alg, '+', direct, c, 0): c;
		}
		if (direct && (!id || alg.nodes[direct].cost < alg.nodes[id].cost)) {
			id = direct;
		}
	}
	if (!id || alg.failed || alg.nodes[id].cost >= ops || alg.nodes[id].cost == UT8_MAX) {
		return NULL;
	}
	RStrBuf *out = r_strbuf_new (NULL);
	if (out && mba_emit (alg.nodes, id, out, reg, false)) {
		return out;
	}
	r_strbuf_free (out);
	return NULL;
}

static RStrBuf *mba_stream_mode(const MbaState *state, const RRegItem *target, const char *expr, const char *reg, MbaStreamKind mode, MbaStreamKind *retry) {
	const bool polynomial = mode == MBA_STREAM_POLY;
	const bool lazy = mode == MBA_STREAM_LAZY;
	const bool semi = mode == MBA_STREAM_MASKED || lazy;
	if (target->size != 32 && target->size != 64) {
		return NULL;
	}
	const int capacity = polynomial || (semi && strlen (expr) >= 1024)? 128: 64;
	const unsigned rows = lazy? MBA_LAZY_META + 2:
		mode == MBA_STREAM_HYBRID? MBA_HYBRID_COEFS:
		mode == MBA_STREAM_WORDPOLY? MBA_WORDPOLY_COEFS:
		polynomial? MBA_POLY_SIDE * MBA_POLY_SIDE:
		semi? 1 + ((1U << MBA_SEMI_VARS) - 1) * target->size:
		mode == MBA_STREAM_DAG? 1: 1U << MBA_PACKED_INPUTS;
	MbaStreamValue stack[128];
	ut64 inline_storage[64 * MBA_WORDPOLY_COEFS];
	const size_t count = (size_t)capacity * rows;
	// Dense polynomial slots are cleared when first materialized;
	// linear, DAG and word-polynomial slots initialize every live row.
	ut64 *storage = count <= R_ARRAY_SIZE (inline_storage)? inline_storage
		: semi && !lazy? R_NEWS (ut64, count): malloc (count * sizeof (ut64));
	if (!storage) {
		return NULL;
	}
	int i;
	for (i = 0; i < capacity; i++) {
		stack[i].rows = storage + i * rows;
	}
	MbaLazyContext *ctx = lazy? R_NEW (MbaLazyContext): NULL;
	if (ctx) {
		memset (ctx->heads, 0, sizeof (ctx->heads));
		ctx->count = 0;
		ctx->framed = false;
		ctx->scale_work = 0;
	}
	RStrBuf *out = lazy && !ctx? NULL: mba_stream_kind (state, target, expr, reg, mode, stack, capacity, retry, ctx);
	free (ctx);
	if (storage != inline_storage) {
		free (storage);
	}
	return out;
}

static RStrBuf *mba_stream(const MbaState *state, const RRegItem *target, const char *expr, const char *reg) {
	const bool polynomial = !strpbrk (expr, "&|^");
	MbaStreamKind retry = MBA_STREAM_MASKED;
	RStrBuf *out = mba_stream_mode (state, target, expr, reg, polynomial? MBA_STREAM_POLY: MBA_STREAM_LINEAR, &retry);
	if (out || polynomial) {
		return out;
	}
	if (retry == MBA_STREAM_DAG) {
		return NULL;
	}
	if (retry == MBA_STREAM_MASKED && strlen (expr) >= 512) {
		out = mba_stream_mode (state, target, expr, reg, MBA_STREAM_LAZY, NULL);
		if (out) {
			return out;
		}
	}
	out = mba_stream_mode (state, target, expr, reg, retry, NULL);
	if (!out && retry == MBA_STREAM_WORDPOLY && strlen (expr) >= 512) {
		out = mba_stream_mode (state, target, expr, reg, MBA_STREAM_HYBRID, NULL);
	}
	return out;
}

static RStrBuf *mba_filter_inner(RReg *regs, const char *expr, const char *reg, bool allow_projection, bool *try_dfg);

// Count before allocating a trace. Only executed tokens consume replay steps.
static int mba_project_size(const char *expr, size_t len) {
	unsigned n = 1;
	size_t i;
	if (len >= ST32_MAX) {
		return 0;
	}
	for (i = 0; i < len; i++) {
		n += expr[i] == ',';
	}
	return n <= MBA_PROJECT_STEPS? n: 0;
}

static RStrBuf *mba_long_project(RReg *regs, const MbaState *original, const char *expr, size_t length, const char *reg, int count, bool *retry) {
	MbaStep *trace = R_NEWS (MbaStep, count);
	if (!trace) {
		return NULL;
	}
	MbaState state;
	mba_state_init (&state, original->gprs);
	state.trace = trace;
	state.trace_cap = count;
	state.low_alias = original->low_alias;
	state.bits = original->bits;
	state.mask = original->mask;
	MbaReg *target = mba_reg (&state, r_strs_from (reg));
	if (target) {
		// Only validated straight-line, non-memory traces take this path.
		// On an unknown result the original projection still has its tape.
		if (!memchr (expr, '?', length) && !memchr (expr, '[', length)
				&& memchr (expr, '~', length) && !memchr (expr, '/', length)
				&& !memchr (expr, '%', length)) {
			mba_path_constant (&state, target, expr, expr + length);
			if (state.trace_known) {
				free (trace);
				if (retry) {
					*retry = false;
				}
				return r_strbuf_newf ("0x%" PFMT64x ",%s,=", state.trace_constant, reg);
			}
		} else {
			mba_path_trace (&state, target, expr, expr + length);
		}
	}
	// Before the replay bound, a skipped arm or a symbolic guard may
	// still yield a smaller DAG. Never displace that solver.
	if (retry) {
		*retry = state.guarded && mba_steps (&state) <= MBA_STEPS;
	}
	RStrBuf *projected = state.complete && !(retry && *retry)? mba_fallback (&state, expr): NULL;
	free (trace);
	if (!projected || !r_strbuf_length (projected) || r_strbuf_length (projected) >= length) {
		r_strbuf_free (projected);
		return NULL;
	}
	const char *slice = r_strbuf_get (projected);
	const size_t len = r_strbuf_length (projected);
	// A live opaque operand would propagate an unknown value through the DAG.
	if (state.live_opaque || (len >= 1024 && strchr (slice, '=') != slice + len - 1
			&& mba_project_size (slice, len) > MBA_STEPS)) {
		return projected;
	}
	RStrBuf *next = mba_filter_inner (regs, slice, reg, false, NULL);
	if (next && r_strbuf_length (next) < r_strbuf_length (projected)) {
		r_strbuf_free (projected);
		return next;
	}
	r_strbuf_free (next);
	return projected;
}

// A bounded sparse physical-bit domain. Out-of-range bits stay unknown;
// no physical addresses are hashed together. Partial writes replace only
// the covered bits.
typedef struct {
	ut64 value[64], known[64], occupied;
	bool valid;
} MbaTraceBits;

static inline bool mba_trace_bit_item(const RRegItem *item) {
	return item->offset >= 0 && (item->size == 1
		|| (item->size == 4 && item->offset % 8 <= 4)
		|| (item->size % 8 == 0 && item->offset % 8 == 0));
}

static inline FUNC_ATTR_ALWAYS_INLINE void mba_trace_lane_write(MbaTraceBits *bits, unsigned lane, ut64 mask, ut64 value, ut64 known) {
	if (lane >= 64) {
		return;
	}
	const unsigned slot = lane;
	const ut64 bit = 1ULL << slot;
	if (!(bits->occupied & bit)) {
		if (!known) {
			return;
		}
		bits->occupied |= bit;
		bits->value[slot] = value & known;
		bits->known[slot] = known;
	} else {
		bits->value[slot] = (bits->value[slot] & ~mask) | (value & known);
		bits->known[slot] = (bits->known[slot] & ~mask) | known;
	}
}

static inline FUNC_ATTR_ALWAYS_INLINE void mba_trace_bit_write(MbaTraceBits *bits, const RRegItem *item, MbaKnown fact) {
	if (!mba_trace_bit_item (item)) {
		bits->valid = false;
		return;
	}
	if (item->type != R_REG_TYPE_GPR) {
		fact = (MbaKnown){0};
	} else if (item->size == 1) {
		// ESIL writes a one-bit register by truthiness, not truncation.
		fact = fact.one? (MbaKnown){ .one = 1 }: fact.zero == UT64_MAX? (MbaKnown){ .zero = 1 }: (MbaKnown){0};
	}
	const unsigned lane = (unsigned)item->offset >> 6, shift = item->offset & 63;
	const ut64 mask = r_num_bitmask (item->size);
	const ut64 known = (fact.zero | fact.one) & mask, v = fact.one & mask;
	mba_trace_lane_write (bits, lane, mask << shift, v << shift, known << shift);
	if (item->size > 64 - shift) {
		mba_trace_lane_write (bits, lane + 1, mask >> (64 - shift), v >> (64 - shift), known >> (64 - shift));
	}
}

static inline FUNC_ATTR_ALWAYS_INLINE MbaKnown mba_trace_lane_read(const MbaTraceBits *bits, unsigned lane) {
	const unsigned slot = lane;
	if (slot < 64 && (bits->occupied & (1ULL << slot))) {
		const ut64 one = bits->value[slot] & bits->known[slot];
		return (MbaKnown){ bits->known[slot] ^ one, one };
	}
	return (MbaKnown){0};
}

static inline FUNC_ATTR_ALWAYS_INLINE MbaKnown mba_trace_literal(ut64 value) {
	return (MbaKnown){ ~value, value };
}

typedef struct {
	MbaKnown fact;
	const RRegItem *reg; // a reference, read only at consumption
} MbaBitWord;

static inline FUNC_ATTR_ALWAYS_INLINE MbaKnown mba_bit_read(const MbaTraceBits *bits, MbaBitWord a) {
	if (!a.reg) {
		return a.fact;
	}
	const RRegItem *item = a.reg;
	const unsigned lane = (unsigned)item->offset >> 6, shift = item->offset & 63;
	const ut64 mask = r_num_bitmask (item->size);
	const MbaKnown low = mba_trace_lane_read (bits, lane);
	MbaKnown fact = { (low.zero >> shift) & mask, (low.one >> shift) & mask };
	if (item->size > 64 - shift) {
		const MbaKnown high = mba_trace_lane_read (bits, lane + 1);
		fact.zero |= (high.zero << (64 - shift)) & mask;
		fact.one |= (high.one << (64 - shift)) & mask;
	}
	fact.zero |= ~mask;
	return fact;
}

static inline FUNC_ATTR_ALWAYS_INLINE MbaKnown mba_trace_bit_binary(char op, MbaKnown a, MbaKnown b) {
	const ut64 ak = a.zero | a.one, bk = b.zero | b.one;
	if (op == '~') {
		if (a.one >= 64) {
			return b;
		}
		if (ak != UT64_MAX) {
			return (MbaKnown){0};
		}
		const unsigned width = a.one;
		if (!width) {
			return mba_trace_literal (0);
		}
		const ut64 low = r_num_bitmask (width), sign = 1ULL << (width - 1);
		return (MbaKnown){ (b.zero & low) | ((b.zero & sign)? ~low: 0),
			(b.one & low) | ((b.one & sign)? ~low: 0) };
	}
	if (ak == UT64_MAX && bk == UT64_MAX) {
		ut64 value;
		return mba_eval (op, a.one, b.one, &value)? mba_trace_literal (value): (MbaKnown){0};
	}
	switch (op) {
	case '&': return (MbaKnown){ a.zero | b.zero, a.one & b.one };
	case '|': return (MbaKnown){ a.zero & b.zero, a.one | b.one };
	case '^': return (MbaKnown){ (a.zero & b.zero) | (a.one & b.one), (a.zero & b.one) | (a.one & b.zero) };
	case '<': case '>':
		if (a.one >= 64) {
			return mba_trace_literal (0);
		}
		if (ak == UT64_MAX) {
			const unsigned n = a.one;
			return op == '<'? (MbaKnown){ (b.zero << n) | r_num_bitmask (n), b.one << n }
				: (MbaKnown){ (b.zero >> n) | ~(UT64_MAX >> n), b.one >> n };
		}
		return (MbaKnown){0};
	case '+': case '-':
		// An unconstrained word can translate the entire modular range.
		if (!ak || !bk) {
			return (MbaKnown){0};
		}
		return mba_known_op (op, a, b, UT64_MAX);
	case '*': {
		if ((ak == UT64_MAX && !a.one) || (bk == UT64_MAX && !b.one)) {
			return mba_trace_literal (0);
		}
		if (ak == UT64_MAX && a.one && !(a.one & (a.one - 1))) {
			const unsigned n = r_bits_ctz64 (a.one);
			return (MbaKnown){ (b.zero << n) | r_num_bitmask (n), b.one << n };
		}
		if (bk == UT64_MAX && b.one && !(b.one & (b.one - 1))) {
			const unsigned n = r_bits_ctz64 (b.one);
			return (MbaKnown){ (a.zero << n) | r_num_bitmask (n), a.one << n };
		}
		if (!ak || !bk) {
			const ut64 possible = ~(ak? a.zero: b.zero);
			return (MbaKnown){ .zero = possible? r_num_bitmask (r_bits_ctz64 (possible)): UT64_MAX };
		}
		MbaKnown k = mba_known_op (op, a, b, UT64_MAX);
		// Both known lower prefixes determine their product modulo 2^n.
		const unsigned na = ak == UT64_MAX? 64: r_bits_ctz64 (~ak);
		const unsigned nb = bk == UT64_MAX? 64: r_bits_ctz64 (~bk);
		const ut64 low = r_num_bitmask (R_MIN (na, nb)), one = (a.one * b.one) & low;
		k.zero |= low ^ one;
		k.one |= one;
		return k;
	}
	}
	return (MbaKnown){0};
}

typedef struct {
	const char *token;
	const RRegItem *item;
	ut32 key;
	ut8 length;
} MbaBitReg;

static MBA_NOINLINE const RRegItem *mba_bit_reg_lookup(const RRegSet *gprs, RStrs token) {
	const RRegItem *item = mba_profile_reg (gprs, token);
	if (!item || item->arena != R_REG_TYPE_GPR || item->ro || item->is_float
			|| item->size < 1 || item->size > 64 || item->offset < -2) {
		return NULL;
	}
	if (item->offset < 0) {
		return item->type == R_REG_TYPE_GPR? item: NULL;
	}
	if ((ut64)item->offset + item->size > (ut64)gprs->arena->size * 8 || !mba_trace_bit_item (item)) {
		return NULL;
	}
	return item;
}

static inline FUNC_ATTR_ALWAYS_INLINE const RRegItem *mba_bit_reg(const RRegSet *gprs, MbaBitReg *cache, RStrs token) {
	const size_t len = r_strs_len (token);
	if (!len || len >= MBA_REG_NAME) {
		return NULL;
	}
	const ut32 key = len == 1? (ut8)*token.a: r_read_le16 (token.a) | ((ut32)r_read_le16 (token.b - 2) << 16);
	MbaBitReg *entry = &cache[((key * 2654435769U) >> 26)];
	if (entry->length == len && entry->key == key && (len <= 4 || !memcmp (entry->token, token.a, len))) {
		return entry->item;
	}
	const RRegItem *item = mba_bit_reg_lookup (gprs, token);
	if (item) {
		*entry = (MbaBitReg){ .token = token.a, .item = item, .key = key, .length = len };
	}
	return item;
}

// Fuse the common stack-neutral flag update without manufacturing and
// consuming its unknown flag value. This has the same stack effect as
// the validated general parser.
static inline const char *mba_bit_weak(const RRegSet *gprs, MbaBitReg *cache, MbaTraceBits *bits, const char *p, const char *end, int *count) {
	while (end - p >= 7 && *count <= MBA_PROJECT_STEPS - 4) {
		const char *dst;
		int n;
		if (*p == '$' && (p[1] == 'z' || p[1] == 'p') && p[2] == ',') {
			dst = p + 3;
			n = 3;
		} else if (*p >= '0' && *p <= '9') {
			const char *q = p + 1 + (p[1] >= '0' && p[1] <= '9');
			if (*q != ',' || end - q < 4 || q[1] != '$' || q[3] != ',' || !mba_flag_index (q[2])) {
				break;
			}
			dst = q + 4;
			n = 4;
		} else {
			break;
		}
		if (end - dst < 5 || memcmp (dst + 2, ",:=", 3) || (dst[5] && dst[5] != ',')) {
			break;
		}
		const RRegItem *item = mba_bit_reg (gprs, cache, r_strs_new (dst, dst + 2));
		if (!item || item->offset < 0) {
			break;
		}
		mba_trace_bit_write (bits, item, (MbaKnown){0});
		*count += n;
		p = dst + 5 + (dst[5] == ',');
	}
	return p;
}

// A direct source, destination and write form a stack-neutral triplet.
// Its fact can be transferred in one iteration rather than three.
static inline bool mba_bit_assign(const RRegSet *gprs, MbaBitReg *cache, MbaTraceBits *bits, MbaBitWord src, const char **next, const char *end, int *count) {
	const char *p = *next;
	if (p == end || *p < 'a' || *p > 'z' || *count > MBA_PROJECT_STEPS - 2) {
		return false;
	}
	const char *comma = mba_token_end (p, end);
	if (comma == end || comma == p || comma + 1 == end) {
		return false;
	}
	const char *op = comma + 1;
	const bool assign = (*op == '=' && (!op[1] || op[1] == ','))
		|| (*op == ':' && op[1] == '=' && (!op[2] || op[2] == ','));
	const bool compound = (*op == '+' || *op == '-' || *op == '*' || *op == '&' || *op == '|' || *op == '^')
		&& op[1] == '=' && (!op[2] || op[2] == ',');
	if (!assign && !compound) {
		return false;
	}
	const RRegItem *dst = mba_bit_reg (gprs, cache, r_strs_new (p, comma));
	if (!dst || dst->offset < 0) {
		return false;
	}
	MbaKnown k = mba_bit_read (bits, src);
	if (compound) {
		k = mba_trace_bit_binary (*op, k, mba_bit_read (bits, (MbaBitWord){ .reg = dst }));
	}
	mba_trace_bit_write (bits, dst, k);
	op += *op == '='? 1: 2;
	*next = op + (*op == ',');
	*count += 2;
	return true;
}

// Prove a constant on a single straight-line stream without allocating a
// dependence graph or materializing a liveness tape. If any prerequisite
// is unsupported, or the target remains unknown, leave the original
// parser entirely untouched.
static MBA_NOINLINE RStrBuf *mba_bit_stream(const RRegSet *gprs, const char *expr, const char *end, const RRegItem *target, const char *reg) {
	MbaTraceBits bits;
	bits.occupied = 0;
	bits.valid = true;
	MbaBitReg cache[64] = {{0}};
	MbaBitWord stack[MBA_STACK];
	int depth = 0, count = 0;
	const char *p = expr;
	while (p < end) {
		if (!depth && (*p == '$' || (*p >= '0' && *p <= '9'))) {
			p = mba_bit_weak (gprs, cache, &bits, p, end, &count);
			if (p == end) {
				break;
			}
		}
		if (++count > MBA_PROJECT_STEPS) {
			return NULL;
		}
		const char *stop = mba_token_end (p, end);
		if (stop == p) {
			return NULL;
		}
		const RStrs token = r_strs_new (p, stop);
		const size_t len = stop - p;
		const char ch = *p;
		p = stop + (stop < end);
		if (ch >= 'a' && ch <= 'z') {
			const RRegItem *item = mba_bit_reg (gprs, cache, token);
			if (!item || depth == MBA_STACK) {
				return NULL;
			}
			const MbaBitWord src = item->offset < 0?
				(MbaBitWord){ .fact = mba_trace_literal (item->offset == -1? 0: UT64_MAX) }
				: (MbaBitWord){ .reg = item };
			if (depth || !mba_bit_assign (gprs, cache, &bits, src, &p, end, &count)) {
				stack[depth++] = src;
			}
			continue;
		}
		if ((ch >= '0' && ch <= '9') || (ch == '-' && len == 2 && token.a[1] == '1')) {
			ut64 literal;
			if (depth == MBA_STACK || !mba_parse_number (token, &literal)) {
				return NULL;
			}
			const MbaBitWord src = { .fact = mba_trace_literal (literal) };
			if (depth || !mba_bit_assign (gprs, cache, &bits, src, &p, end, &count)) {
				stack[depth++] = src;
			}
			continue;
		}
		const bool arithmetic = mba_arithmetic (ch);
		const bool compound = arithmetic && len == 2 && token.a[1] == '=';
		const bool assign = (ch == '=' && len == 1) || (ch == ':' && len == 2 && token.a[1] == '=');
		const bool longmul = ch == 'L' && r_strs_equals_str (token, "L*");
		const bool right = (ch == '>' && len == 2 && token.a[1] == '>') || (ch == 'L' && r_strs_equals_str (token, "LSR"));
		const bool binary = (arithmetic && len == 1) || (ch == '<' && len == 2 && token.a[1] == '<')
			|| right || longmul || (ch == '~' && len == 1);
		if (binary || assign || compound) {
			if (depth < 2) {
				return NULL;
			}
			const MbaBitWord dst = stack[--depth], src = stack[--depth];
			const MbaKnown a = mba_bit_read (&bits, src);
			MbaKnown k = a;
			if (!assign) {
				const MbaKnown b = mba_bit_read (&bits, dst);
				k = mba_trace_bit_binary (longmul? '*': right? '>': ch, a, b);
			}
			if (assign || compound) {
				if (!dst.reg) {
					return NULL;
				}
				mba_trace_bit_write (&bits, dst.reg, k);
			} else {
				if (longmul) {
					stack[depth++] = (MbaBitWord){0}; // high word remains unknown
				}
				stack[depth++] = (MbaBitWord){ .fact = k };
			}
			continue;
		}
		if (len == 2 && ch == '$') {
			const char f = token.a[1];
			const bool pop = f != 'z' && f != 'p';
			if ((pop && !mba_flag_index (f)) || depth < pop || depth - pop == MBA_STACK) {
				return NULL;
			}
			depth -= pop;
			stack[depth++] = (MbaBitWord){0};
			continue;
		}
		if (ch == '=' && len == 2 && token.a[1] == '=') {
			if (depth < 2) {
				return NULL;
			}
			depth -= 2;
			continue;
		}
		if ((ch == '!' && len == 1) || (ch == 'N' && r_strs_equals_str (token, "NUM"))) {
			if (!depth) {
				return NULL;
			}
			MbaKnown k = mba_bit_read (&bits, stack[depth - 1]);
			if (ch == '!') {
				k = k.one? mba_trace_literal (0): k.zero == UT64_MAX? mba_trace_literal (1): (MbaKnown){ .zero = ~1ULL };
			}
			stack[depth - 1] = (MbaBitWord){ .fact = k };
			continue;
		}
		if ((ch == 'S' && r_strs_equals_str (token, "SWAP")) || (ch == 'R' && r_strs_equals_str (token, "ROT"))) {
			const int n = ch == 'S'? 2: 3;
			if (depth < n) {
				return NULL;
			}
			const MbaBitWord first = stack[depth - n];
			int j;
			for (j = depth - n; j < depth - 1; j++) {
				stack[j] = stack[j + 1];
			}
			stack[depth - 1] = first;
			continue;
		}
		if (ch == 'D' && r_strs_equals_str (token, "DUP")) {
			if (!depth || depth == MBA_STACK) {
				return NULL;
			}
			stack[depth] = stack[depth - 1];
			depth++;
			continue;
		}
		if (ch == 'P' && r_strs_equals_str (token, "POP")) {
			if (!depth) {
				return NULL;
			}
			depth--;
			continue;
		}
		// These are pure two-operand operations; their values remain
		// unknown, but other independent register facts still survive.
		if (r_strs_equals_str (token, "ASR") || r_strs_equals_str (token, "ROR")
				|| r_strs_equals_str (token, "ROL") || r_strs_equals_str (token, "CLZ")
				|| r_strs_equals_str (token, "<") || r_strs_equals_str (token, ">")
				|| r_strs_equals_str (token, "<=") || r_strs_equals_str (token, ">=")) {
			if (depth < 2) {
				return NULL;
			}
			depth--;
			stack[depth - 1] = (MbaBitWord){0};
			continue;
		}
		// No branches, memory, division, traps, or unrecognized operations.
		return NULL;
	}
	if (depth || !bits.valid) {
		return NULL;
	}
	const MbaKnown result = mba_bit_read (&bits, (MbaBitWord){ .reg = target });
	return (result.zero | result.one) == UT64_MAX? r_strbuf_newf ("0x%" PFMT64x ",%s,=", result.one, reg): NULL;
}

// Cheap lexical witness of a literal register write. The complete trace
// parser remains the authority on valid tokens and register semantics.
static bool mba_trace_seed(const char *expr) {
	const char *p = expr;
	while ((p = strchr (p, '='))) {
		const char *eq = p++;
		if (*p && *p != ',') {
			continue;
		}
		if (eq > expr && eq[-1] == ':') {
			continue;
		}
		if (eq == expr || eq[-1] != ',') {
			continue;
		}
		const char *dst = eq - 1;
		while (dst > expr && dst[-1] != ',') {
			dst--;
		}
		if (dst == expr || *dst < 'a' || *dst > 'z') {
			continue;
		}
		const char *src = dst - 1;
		while (src > expr && src[-1] != ',') {
			src--;
		}
		if ((*src >= '0' && *src <= '9') || (*src == '-' && src[1] == '1')) {
			return true;
		}
	}
	return false;
}


static MBA_NOINLINE RStrBuf *mba_terminal_bit_stream(const MbaState *state, const MbaReg *target, const char *expr, size_t length, const char *reg) {
	if (!state->low_alias || target->item->size < 32 || !mba_trace_bit_item (target->item)
			|| memchr (expr, '?', length) || memchr (expr, '[', length)
			|| memchr (expr, '/', length) || memchr (expr, '%', length) || !mba_trace_seed (expr)) {
		return NULL;
	}
	return mba_bit_stream (state->gprs, expr, expr + length, target->item, reg);
}

static RStrBuf *mba_filter_inner(RReg *regs, const char *expr, const char *reg, bool allow_projection, bool *try_dfg) {
	MbaStep trace[MBA_STEPS];
	MbaState state;
	mba_state_init (&state, r_reg_regset_get (regs, R_REG_TYPE_GPR));
	state.trace = trace;
	state.trace_cap = MBA_STEPS;
	state.nnodes = 1;
	state.budget = MBA_PRODUCTS;
	state.low_alias = regs->endian == R_SYS_ENDIAN_LITTLE;
	state.try_dfg = try_dfg;
	if (!state.gprs || !state.gprs->ht_regs || !state.gprs->arena) {
		return NULL;
	}
	MbaReg *target = mba_reg (&state, r_strs_from (reg));
	if (!target || target->item->type != R_REG_TYPE_GPR || target->item->offset % 8) {
		return NULL;
	}
	// The interpreter also splits at semicolons, including inside skipped arms.
	if (strchr (expr, ';')) {
		return r_strbuf_new (expr);
	}
	const size_t length = strlen (expr);
	bool terminal_signext = false;
	state.zero_extend = mba_final_low_alias (&state, target->item, expr, length, reg, target->length, &terminal_signext);
	state.bits = state.zero_extend || target->item->size == 32? 32: 64;
	state.mask = r_num_bitmask (state.bits);
	// Long pure expressions can exhaust the graph even with shallow stacks.
	// Avoid the streaming setup for ordinary mixed instruction windows.
	const bool pure = length && strchr (expr, '=') == expr + length - 1;
	// A short trace ending in a sign-extension assignment is a bounded
	// opportunity for a proof without a DAG. All other inputs keep the
	// existing parser, without scanning them to look for candidate sites.
	if (R_UNLIKELY (terminal_signext && allow_projection && !pure)) {
		RStrBuf *out = mba_terminal_bit_stream (&state, target, expr, length, reg);
		if (out) {
			return out;
		}
	}
	state.pure = pure;
	const bool streamed = length >= 256 && pure;
	if (streamed) {
		RStrBuf *out = mba_stream (&state, target->item, expr, reg);
		if (out) {
			return out;
		}
		if (length >= 512) {
			out = mba_stream_mode (&state, target->item, expr, reg, MBA_STREAM_DAG, NULL);
			if (out) {
				return out;
			}
			r_strbuf_free (out);
		}
	}
	// Project oversized mixed traces before constructing the DAG. A guard
	// may shorten the executed path enough to fit the ordinary replay.
	const int projection_size = allow_projection && !streamed && target->item->size >= 32 && length >= 1024
		? mba_project_size (expr, length): 0;
	if (projection_size > MBA_STEPS) {
		bool retry = true;
		RStrBuf *out = mba_long_project (regs, &state, expr, length, reg, projection_size, &retry);
		if (!retry) {
			return out? out: r_strbuf_new (expr);
		}
	}
	// Replay only masks not covered by previously visited branch sites.
	// Constant branches and nested skipped arms do not consume a choice.
	unsigned covered = 0;
	bool written = false;
	while (covered != (1U << MBA_PATHS) - 1) {
		const unsigned choices = r_bits_ctz32 (~covered);
		state.decisions = 0;
		state.complete = false;
		state.nsteps = 0;
		state.budget = MBA_PRODUCTS;
		int i;
		for (i = 0; i < state.nregs; i++) {
			MbaReg *r = &state.regs[i];
			r->written = false;
			r->value = 0;
		}
		const ut16 value = mba_path_dag (&state, target, expr, expr + length, choices);
		if (!value || target->item->size < 32 || (state.nguards && state.memory)) {
			if (state.incomplete || mba_steps (&state) == MBA_STEPS) {
				RStrBuf *out = NULL;
				if (pure && !state.npaths && !state.nguards) {
					out = streamed? (length >= 512? NULL: mba_stream_mode (&state, target->item, expr, reg, MBA_STREAM_DAG, NULL))
						: mba_stream (&state, target->item, expr, reg);
				} else if (projection_size && projection_size <= MBA_STEPS && !state.nguards && !state.guarded) {
					out = mba_long_project (regs, &state, expr, length, reg, projection_size, NULL);
				}
				if (out) {
					return out;
				}
			}
			return mba_fallback (&state, expr);
		}
		written |= target->written;
		state.roots[state.npaths] = value;
		state.false_arms[state.npaths] = choices;
		state.ends[state.npaths++] = state.nnodes;
		if (!state.nguards) {
			break;
		}
		const unsigned mask = state.decisions;
		for (i = 0; i < MBA_PATHS; i++) {
			if ((i & mask) == (choices & mask)) {
				covered |= 1U << i;
			}
		}
		// Every replay must cover at least its own assignment.
		if (!(covered & (1U << choices))) {
			return r_strbuf_new (expr);
		}
	}
	if (!written) {
		return mba_fallback (&state, expr);
	}
	ut16 root = state.roots[0];
	// Compare after the shared suffix. OR combines exact word equalities
	// without cancellation between path differences.
	int i;
	for (i = 1; i < state.npaths; i++) {
		const ut16 diff = mba_node (&state, (MbaNode){ .op = '-', .a = state.roots[0], .b = state.roots[i] });
		root = i == 1? diff: mba_node (&state, (MbaNode){ .op = '|', .a = root, .b = diff });
		if (!root || !diff) {
			return r_strbuf_new (expr);
		}
	}
	RStrBuf *result = mba_slice (&state, root, reg);
	if (!result && streamed && length < 512) {
		result = mba_stream_mode (&state, target->item, expr, reg, MBA_STREAM_DAG, NULL);
	}
	if (pure && !streamed && !state.nguards && !state.memory && length >= 64) {
		bool masked = false, compatible = true;
		ut16 i;
		for (i = 1; i < state.nnodes && compatible; i++) {
			const MbaNode *n = &state.nodes[i];
			const MbaNode *a = &state.nodes[n->a], *b = &state.nodes[n->b];
			if (n->op == '&' || n->op == '|' || n->op == '^') {
				compatible = strchr ("ni&|^", a->op) && strchr ("ni&|^", b->op);
				masked |= (a->op == 'n' && (a->literal & state.mask) && (a->literal & state.mask) != state.mask)
					|| (b->op == 'n' && (b->literal & state.mask) && (b->literal & state.mask) != state.mask);
			} else if (n->op == '*') {
				compatible = a->op == 'n' || b->op == 'n';
			}
		}
		if (masked && compatible) {
			RStrBuf *out = mba_stream_mode (&state, target->item, expr, reg, MBA_STREAM_MASKED, NULL);
			if (out) {
				// Pure expression trees are compared by token count, not spelling.
				const char *a = result? r_strbuf_get (result): expr;
				const char *b = r_strbuf_get (out);
				unsigned ac = 0, bc = 0;
				for (; *a; a++) {
					ac += *a == ',';
				}
				for (; *b; b++) {
					bc += *b == ',';
				}
				if (bc < ac) {
					r_strbuf_free (result);
					result = out;
				} else {
					r_strbuf_free (out);
				}
			}
		}
	}
	return result? result: mba_fallback (&state, expr);
}

R_IPI RStrBuf *r_anal_esil_mba_filter(RReg *regs, const char *expr, const char *reg, bool *try_dfg) {
	return mba_filter_inner (regs, expr, reg, true, try_dfg);
}
