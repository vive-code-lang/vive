#ifndef VIVE_CORE_H
#define VIVE_CORE_H

#ifndef __cplusplus
#include <assert.h>
#include <stdalign.h>
#include <stdbool.h>
#endif
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* GCC lowers whole fixed-size array moves to string copies in cold
   workers. Expose their short element loops to scalar replacement. */
#if defined(__GNUC__) && !defined(__clang__) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)
#define VV_UNROLL_COPY() _Pragma("GCC unroll 16")
#else
#define VV_UNROLL_COPY()
#endif

/* Shared by C workers and C++ callers of the generated headers. */
typedef struct vv_span {
    const uint64_t *data;
    size_t len;
} vv_span;

typedef struct vv_slice {
    const void *data;
    size_t len;
} vv_slice;

typedef struct vv_bytes {
    const uint8_t *data;
    size_t len;
} vv_bytes;

typedef struct vv_mutbytes {
    uint8_t *data;
    size_t len;
} vv_mutbytes;

typedef struct vv_buffer {
    void *data;
    size_t len, cap;
} vv_buffer;

typedef struct vv_slots {
    void *data;
    unsigned char *used;
    size_t len, cap;
} vv_slots;

/* A zero-initialized handle carries one checked slot store between calls.
   The binding owns its resident layout and finalizer. */
typedef struct vv_slot_state {
    vv_slots slots;
    void (*drop)(vv_slots *);
    bool failed;
} vv_slot_state;

typedef struct vv_buffer_state {
    vv_buffer buffer;
    void (*drop)(vv_buffer *);
    bool failed;
} vv_buffer_state;

#ifdef __cplusplus
#define VV_STATE_INLINE extern "C++" inline
#else
#define VV_STATE_INLINE static inline
#endif
/* An open method may reenter the package through this store's original handle.
   Binding through the loan preserves the worker's pointer provenance. */
typedef struct vv_slot_loan {
    vv_slots *store;
    vv_slot_state *bound;
} vv_slot_loan;

VV_STATE_INLINE vv_slot_state *vv_slot_loan_bind(vv_slot_loan *loan, vv_slot_state *owner) {
    if (loan->store != &owner->slots) return NULL;
    loan->bound = (vv_slot_state *)loan->store;
    return loan->bound;
}

typedef struct vv_buffer_loan {
    vv_buffer *store;
    vv_buffer_state *bound;
} vv_buffer_loan;

VV_STATE_INLINE vv_buffer_state *vv_buffer_loan_bind(vv_buffer_loan *loan, vv_buffer_state *owner) {
    if (loan->store != &owner->buffer) return NULL;
    loan->bound = (vv_buffer_state *)loan->store;
    return loan->bound;
}

VV_STATE_INLINE void vv_slot_state_dispose(vv_slot_state *state) {
    if (state->drop) state->drop(&state->slots);
    const vv_slot_state empty = {{NULL, NULL, 0, 0}, NULL, false};
    *state = empty;
}

VV_STATE_INLINE void vv_buffer_state_dispose(vv_buffer_state *state) {
    if (state->drop) state->drop(&state->buffer);
    const vv_buffer_state empty = {{NULL, 0, 0}, NULL, false};
    *state = empty;
}

/* A shared reference borrows a value and its package identity. A whole
   owner lends its live disposer slot, so a reset invalidates that loan. */
#ifdef __cplusplus
#define VV_READ_STATE(State) using state_type = State;
#else
#define VV_READ_STATE(State)
#endif
#define VV_READ_OWNER(Name, Borrow, State, Value) \
    typedef struct Name { \
        const Value *value; \
        void (*const *domain)(Value *); \
        VV_READ_STATE(State) \
    } Name; \
    VV_STATE_INLINE Name Borrow(const State *owner) { \
        Name result = {owner ? &owner->value : NULL, owner ? &owner->drop : NULL}; \
        return result; \
    }

/* The declaring worker supplies the resident and its disposer. A temporary
   carrier lives only inside the host scope. Its null disposer records a fault
   even after the temporary and all pointers into it have gone away. */
#if defined(__cplusplus) && __cplusplus >= 202002L
extern "C++" { namespace vive::borrowed::detail { template<class> struct loan_ops; } }
#define VV_RECORD_METHODS(Name) \
    extern "C++" { template<> struct vive::borrowed::detail::loan_ops<Name> { \
        static constexpr auto bind = Name##_bind, open = Name##_open; \
        static constexpr auto close = Name##_close; \
    }; }
#else
#define VV_RECORD_METHODS(Name)
#endif
#define VV_OWNER_LOAN(Name, State, Value) \
    typedef struct Name { Value *value; State *bound; void (*drop)(Value *); } Name; \
    VV_STATE_INLINE State *Name##_bind(Name *loan, State *owner) { \
        if (!loan->drop || loan->value != &owner->value || !owner->drop) return NULL; \
        if (loan->bound && loan->bound != owner) return NULL; \
        loan->bound = (State *)loan->value; \
        return loan->bound; \
    } \
    VV_STATE_INLINE State *Name##_open(Name *loan, State *temp) { \
        if (!loan->drop || (loan->bound && !loan->bound->drop)) return NULL; \
        if (!loan->bound) { \
            temp->value = *loan->value; \
            temp->drop = loan->drop; \
            loan->bound = temp; \
        } \
        return loan->bound; \
    } \
    VV_STATE_INLINE void Name##_close(Name *loan, State *temp) { \
        if (loan->bound != temp) return; \
        if (temp->drop) *loan->value = temp->value; \
        else loan->drop = NULL; \
        loan->bound = NULL; \
    } \
    VV_RECORD_METHODS(Name)

/* Typed, translation-unit-local entry for a selected package export. */
#define VIVE_INLINE_FN(symbol) vv_inline_##symbol

#if defined(__cplusplus) && __cplusplus >= 201703L
extern "C++" {
namespace vive {
namespace {
/* Resolve on instantiation. Eagerly storing every address makes debug
   builds emit unused workers, including their external dependencies. */
template<auto Function>
constexpr auto entry_address() { return Function; }

template<auto Function>
constexpr auto entry = entry_address<Function>();
}
}
}
#define VV_HEADER_ENTRY(scope, symbol)                                  \
  extern "C++" { namespace vive { namespace {                           \
    template<> constexpr auto entry_address<&scope symbol>() {          \
      return &scope VIVE_INLINE_FN(symbol);                             \
    }                                                                   \
  } } }
#else
#define VV_HEADER_ENTRY(scope, symbol)
#endif

#ifdef __cplusplus
#define VV_RESTRICT __restrict
#define VV_LITERAL(T) T
#define VV_ZERO(T) T{}
extern "C++" {
namespace vive {
namespace detail {
// Only the disposer distinguishes a live private payload from a vacant one.
// A moved-from store also exposes its size and failure state.
template<class State> void vacate(State& state) noexcept { state.drop = nullptr; }
inline void vacate(vv_slot_state& state) noexcept { state = {}; }
inline void vacate(vv_buffer_state& state) noexcept { state = {}; }

// C carriers are trivially copyable. Transfer their representation without
// evaluating fields of a vacant payload or an inactive variant arm.
template<class State> void move_state(State& to, State& from) noexcept {
    memcpy(&to, &from, sizeof(State));
    vacate(from);
}

template<class State, void (*Dispose)(State*)>
class owned_state {
    State state_;

public:
    owned_state() noexcept { vacate(state_); }
    owned_state(const owned_state&) = delete;
    owned_state& operator=(const owned_state&) = delete;

    owned_state(owned_state&& other) noexcept {
        move_state(state_, other.state_);
    }
    owned_state& operator=(owned_state&& other) noexcept {
        if (this != &other) {
            reset();
            move_state(state_, other.state_);
        }
        return *this;
    }
    ~owned_state() { reset(); }

    State* get() noexcept { return &state_; }
    const State* get() const noexcept { return &state_; }
    void reset() noexcept { Dispose(&state_); }
};

/* Nested host methods must use the pointer derived from the current loan. */
template<class State, void (*Dispose)(State*), class Loan, State* (*Bind)(Loan*, State*)>
class reentrant_state {
    owned_state<State, Dispose> owner_;
    State *current_ = owner_.get();
public:
    using loan_type = Loan;
    reentrant_state() noexcept = default;
    reentrant_state(const reentrant_state&) = delete;
    reentrant_state& operator=(const reentrant_state&) = delete;
    State *get() noexcept { return current_; }
    const State *get() const noexcept { return current_; }
    void reset() noexcept { owner_.reset(); }

    template<class F> bool with_loan(Loan *loan, F&& visit) {
        auto *bound = Bind(loan, current_);
        if (!bound) return false;
        struct scope {
            State *&current, *previous;
            ~scope() { current = previous; }
        } restore{current_, current_};
        current_ = bound;
        return visit();
    }
};
}

template<class T> class buffer;
template<class T> class opaque_buffer;
template<class State> class value_owner;
template<class State, class Read> class value_ref;
class slot_state : public detail::owned_state<vv_slot_state, vv_slot_state_dispose> {};
class reentrant_slot_state : public detail::reentrant_state<
    vv_slot_state, vv_slot_state_dispose, vv_slot_loan, vv_slot_loan_bind> {};
class reentrant_buffer_state : public detail::reentrant_state<
    vv_buffer_state, vv_buffer_state_dispose, vv_buffer_loan, vv_buffer_loan_bind> {};
}

/* A temporary call operand stays live through the full call expression. */
template <typename T> static inline T *vv_arg_address(T &&value) { return &value; }
}
#else
#define VV_RESTRICT restrict
#define VV_LITERAL(T) (T)
#define VV_ZERO(T) (T){0}
#define vv_arg_address(...) (&(__VA_ARGS__))
#endif

#ifdef __has_builtin
#define VV_HAS_BUILTIN(op) __has_builtin(op)
#else
#define VV_HAS_BUILTIN(op) 0
#endif

/* The checked lane graph supplies unsigned operands of the same width.
   A min and a max of the same pair can each issue as one instruction. */
#if VV_HAS_BUILTIN(__builtin_elementwise_min) && VV_HAS_BUILTIN(__builtin_elementwise_max)
#define VV_LANE_MIN(T, a, b) __builtin_elementwise_min((a), (b))
#define VV_LANE_MAX(T, a, b) __builtin_elementwise_max((a), (b))
#else
#define VV_LANE_PICK(T, pred, a, b) (((T)(pred) & (a)) | (~(T)(pred) & (b)))
#define VV_LANE_MIN(T, a, b) VV_LANE_PICK(T, (a) < (b), a, b)
#define VV_LANE_MAX(T, a, b) VV_LANE_PICK(T, (a) > (b), a, b)
#endif

/* A fixed-size memcpy can use a host word when its byte order is known. */
#if VV_HAS_BUILTIN(__builtin_bswap16) && VV_HAS_BUILTIN(__builtin_bswap32) && VV_HAS_BUILTIN(__builtin_bswap64)
#define VV_SWAP_WORD(bits, value) __builtin_bswap##bits(value)
#endif
#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#define VV_LITTLE_WORD(bits, value) (value)
#ifdef VV_SWAP_WORD
#define VV_BIG_WORD VV_SWAP_WORD
#endif
#elif defined(__BYTE_ORDER__) && defined(__ORDER_BIG_ENDIAN__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
#define VV_BIG_WORD(bits, value) (value)
#ifdef VV_SWAP_WORD
#define VV_LITTLE_WORD VV_SWAP_WORD
#endif
#endif

/* Pack at most 64 consecutive bytes, each known to be 0 or 1. */
static inline uint64_t vv_pack_flags(const unsigned char *used, uint64_t n) {
    uint64_t mask = 0, i = 0;
#ifdef VV_LITTLE_WORD
    for (; i + 8 <= n; i += 8) {
        uint64_t word;
        memcpy(&word, used + i, sizeof(word));
        uint64_t byte = (VV_LITTLE_WORD(64, word) * UINT64_C(0x0102040810204080)) >> 56;
        mask |= byte << i;
    }
#endif
    for (; i < n; ++i) mask |= (uint64_t)(used[i] != 0) << i;
    return mask;
}

/* Dense boolean vectors let the compiler keep predicates in mask registers.
   The caller supplies a width of 8, 16, 32 or 64 and its matching integer. */
#if defined(__clang__) && __clang_major__ >= 16 && !defined(VV_LANES_PORTABLE) && \
    (!defined(__ARM_ARCH) || defined(__ARM_NEON)) && \
    defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#define VV_FLAG_VECTORS 1
#define VV_NATIVE_PACK_FLAGS(bits, src, dst) do { \
    typedef uint8_t vv_flags __attribute__((ext_vector_type(bits))); \
    typedef bool vv_mask __attribute__((ext_vector_type(bits))); \
    vv_flags lanes; \
    (memcpy)(&lanes, src, sizeof(lanes)); \
    vv_mask packed = __builtin_convertvector(lanes, vv_mask); \
    (memcpy)(&(dst), &packed, sizeof(dst)); \
} while (0)
#else
#define VV_NATIVE_PACK_FLAGS(bits, src, dst) ((dst) = vv_pack_flags(src, bits))
#endif

#if defined(__ARM_ARCH_ISA_A64) && defined(__ARM_NEON) && !defined(VV_LANES_PORTABLE) && \
    defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#if VV_HAS_BUILTIN(__builtin_aarch64_addpv16qi_uuu)
#define VV_ADD_PAIRS(a, b) ((vv_mask_bytes)__builtin_aarch64_addpv16qi_uuu((a), (b)))
#elif VV_HAS_BUILTIN(__builtin_neon_vpaddq_v)
/* Clang's NEON type code 48 denotes a vector of 16 unsigned bytes. */
typedef signed char vv_signed_bytes __attribute__((vector_size(16)));
#define VV_ADD_PAIRS(a, b) \
    ((vv_mask_bytes)__builtin_neon_vpaddq_v((vv_signed_bytes)(a), (vv_signed_bytes)(b), 48))
#endif
#endif

#ifdef VV_ADD_PAIRS
/* For masks of 16, 32 or 64 bits, weight each flag within its octet and sum
   adjacent pairs three times. Only the first bits/8 bytes are live. */
typedef uint8_t vv_mask_bytes __attribute__((vector_size(16)));
static inline uint64_t vv_pack_blocks(const uint8_t *src, unsigned bits) {
    const vv_mask_bytes weights = {1,2,4,8,16,32,64,128, 1,2,4,8,16,32,64,128};
    vv_mask_bytes v[4];
    for (unsigned i = 0; i < bits / 16; ++i) {
        vv_mask_bytes x;
        (memcpy)(&x, src + 16 * i, sizeof(x));
        v[i] = -x & weights;
    }
    vv_mask_bytes lo = VV_ADD_PAIRS(v[0], bits == 16 ? v[0] : v[1]);
    vv_mask_bytes hi = bits == 64 ? VV_ADD_PAIRS(v[2], v[3]) : lo;
    lo = VV_ADD_PAIRS(lo, hi);
    lo = VV_ADD_PAIRS(lo, lo);
    uint64_t low;
    (memcpy)(&low, &lo, sizeof(low));
    return low & (UINT64_MAX >> (64 - bits));
}
/* A full vector of byte predicates can use the same pairwise sums.
   Keep the lane loop available to the GNU vectorizer. */
#if defined(__GNUC__) && !defined(__clang__)
#define VV_PACK_COMPARISONS16(src, dst) ((dst) = (uint16_t)vv_pack_blocks(src, 16))
#define VV_COMPARISON_LOOP16 _Pragma("GCC unroll 1")
#endif
#undef VV_ADD_PAIRS
#define VV_PACK_FLAGS(bits, src, dst) do { \
    if ((bits) <= 16) VV_NATIVE_PACK_FLAGS(bits, src, dst); \
    else (dst) = (uint##bits##_t)vv_pack_blocks(src, bits); \
} while (0)
#else
#define VV_PACK_FLAGS VV_NATIVE_PACK_FLAGS
#endif

#if !defined(__clang__) && !defined(VV_LANES_PORTABLE) && defined(__SSE2__) && \
    VV_HAS_BUILTIN(__builtin_convertvector) && VV_HAS_BUILTIN(__builtin_ia32_pmovmskb128)
#define VV_FLAG_VECTORS16 1
#define VV_PACK_COMPARISONS16(src, dst) do { \
    typedef char vv_flags __attribute__((vector_size(16))); \
    vv_flags lanes; \
    (memcpy)(&lanes, src, sizeof(lanes)); \
    (dst) = (uint16_t)__builtin_ia32_pmovmskb128(-lanes); \
} while (0)
#endif
#ifndef VV_PACK_COMPARISONS16
#define VV_PACK_COMPARISONS16(src, dst) VV_PACK_FLAGS(16, src, dst)
#endif
#ifndef VV_COMPARISON_LOOP16
#define VV_COMPARISON_LOOP16
#endif

typedef struct { uint64_t hi, lo; } vv_product_words;

static inline vv_product_words vv_word_product(uint64_t a, uint64_t b) {
#if defined(__SIZEOF_INT128__)
    const __uint128_t full = (__uint128_t)a * b;
    const vv_product_words result = {(uint64_t)(full >> 64), (uint64_t)full};
#else
    const uint64_t al = (uint32_t)a, bl = (uint32_t)b;
    const uint64_t ah = a >> 32, bh = b >> 32;
    const uint64_t ll = al * bl, hl = ah * bl, lh = al * bh;
    const uint64_t carry = (ll >> 32) + (uint32_t)hl + (uint32_t)lh;
    const vv_product_words result = {ah * bh + (hl >> 32) + (lh >> 32) + (carry >> 32),
                                     (carry << 32) | (uint32_t)ll};
#endif
    return result;
}

static inline uint64_t vv_clz64(uint64_t word) {
    if (!word) return 64;
#if !defined(VV_PORTABLE_BITCOUNT) && (defined(__GNUC__) || defined(__clang__))
    return __builtin_clzll(word) - (sizeof(unsigned long long) * CHAR_BIT - 64);
#else
    uint64_t count = 0;
    while (!(word & (UINT64_C(1) << 63))) {
        word <<= 1;
        ++count;
    }
    return count;
#endif
}

/* Count all 64 bits of a zero-extended word. */
static inline uint64_t vv_clz64_from32(uint32_t word) {
#if !defined(VV_PORTABLE_BITCOUNT) && (defined(__GNUC__) || defined(__clang__)) && UINT_MAX == UINT32_MAX
    return 32 + (word ? __builtin_clz(word) : 32);
#else
    return vv_clz64(word);
#endif
}

/* The sentinel gives clz32(d - 1) including the all-zero case.
   The extra reciprocal bit selects n times the rounded-up factor
   or (n + 1) times the rounded-down factor. Both fit uint64_t. */
static inline uint32_t vv_invariant_quotient32(uint32_t n, uint64_t d) {
    const unsigned zeros = (unsigned)vv_clz64(((d - 1) << 32) | UINT32_C(0x80000000));
    const uint64_t key = (UINT64_MAX / d) >> zeros;
    const uint32_t factor = (uint32_t)((key + 1) >> 1);
    const uint32_t bias = (key & 1) ? 0 : factor;
    return (uint32_t)(((uint64_t)n * factor + bias) >> (63 - zeros));
}

static inline uint64_t vv_ctz64(uint64_t word) {
    if (!word) return 64;
#if !defined(VV_PORTABLE_BITCOUNT) && (defined(__GNUC__) || defined(__clang__))
    return __builtin_ctzll(word);
#else
    uint64_t count = 0;
    while (!(word & 1)) {
        word >>= 1;
        ++count;
    }
    return count;
#endif
}

/* The first set bit is a power of two, permitting a vector leading count. */
static inline uint64_t vv_ctz64_from32(uint32_t word) {
#if !defined(VV_PORTABLE_BITCOUNT) && (defined(__GNUC__) || defined(__clang__)) && UINT_MAX == UINT32_MAX
    if (!word) return 64;
    return 31 - __builtin_clz(word & -word);
#else
    return vv_ctz64(word);
#endif
}

static inline uint64_t vv_select(bool test, uint64_t yes, uint64_t no) {
#ifdef __clang__
    return __builtin_unpredictable(test) ? yes : no;
#else
    return test ? yes : no;
#endif
}
static inline uint32_t vv_select32(bool test, uint32_t yes, uint32_t no) {
#ifdef __clang__
    return __builtin_unpredictable(test) ? yes : no;
#else
    return test ? yes : no;
#endif
}

/* If one operand fits, clipping its peer to the lane maximum preserves min. */
static inline uint64_t vv_word_min(uint64_t x, uint64_t y) {
#ifdef __clang__
#if __has_builtin(__builtin_elementwise_min)
    if (__builtin_constant_p(x <= UINT16_MAX) && x <= UINT16_MAX) {
        uint16_t right = y < UINT16_MAX ? (uint16_t)y : UINT16_MAX;
        return __builtin_elementwise_min((uint16_t)x, right);
    }
    if (__builtin_constant_p(y <= UINT16_MAX) && y <= UINT16_MAX) {
        uint16_t left = x < UINT16_MAX ? (uint16_t)x : UINT16_MAX;
        return __builtin_elementwise_min(left, (uint16_t)y);
    }
#endif
#endif
    return vv_select(x < y, x, y);
}

static inline uint64_t vv_word_max(uint64_t x, uint64_t y) {
#ifdef __clang__
#if __has_builtin(__builtin_elementwise_max)
    if (__builtin_constant_p((x | y) <= UINT16_MAX) && (x | y) <= UINT16_MAX)
        return __builtin_elementwise_max((uint16_t)x, (uint16_t)y);
#endif
#endif
    return vv_select(x < y, y, x);
}

#ifndef __cplusplus
#include "allocation.h"

/* Optional alignment for whole blocks of fresh storage.
   Existing allocations retain ordinary realloc semantics. */
#if defined(VIVE_PAYLOAD_ALIGNMENT) && !defined(VV_MALLOC) && !defined(VV_CALLOC) && \
    !defined(VV_REALLOC) && !defined(VV_FREE) && !defined(VV_OVERWRITE_ALLOC)
_Static_assert(VIVE_PAYLOAD_ALIGNMENT > 0 && VIVE_PAYLOAD_ALIGNMENT <= SIZE_MAX &&
               (VIVE_PAYLOAD_ALIGNMENT & (VIVE_PAYLOAD_ALIGNMENT - 1)) == 0,
               "VIVE_PAYLOAD_ALIGNMENT must be a positive power of two");
static inline void *vv_fresh_payload(size_t bytes, bool zero) {
    const size_t alignment = VIVE_PAYLOAD_ALIGNMENT;
    if (alignment <= alignof(max_align_t) || bytes % alignment != 0)
        return zero ? calloc(1, bytes) : malloc(bytes);
    void *data = aligned_alloc(alignment, bytes);
    if (zero && data) memset(data, 0, bytes);
    return data;
}
#define vv_payload_alloc(bytes) vv_fresh_payload((bytes), false)
#define vv_payload_calloc(n, s) vv_fresh_payload((n) * (s), true)
static inline void *vv_payload_reserve(void *data, size_t bytes) {
    return data ? realloc(data, bytes) : vv_payload_alloc(bytes);
}
#else
#define vv_payload_alloc VV_MALLOC
#define vv_payload_calloc VV_CALLOC
#define vv_payload_reserve VV_REALLOC
#endif

/* Untimed tests can supply allocators with the same signatures as libc. */
/* Custom allocators retain their zero-allocation hook unless they explicitly
   supply an equivalent allocation attempt for a completely overwritten owner. */
#ifndef VV_OVERWRITE_ALLOC
#if !defined(VV_MALLOC) && !defined(VV_CALLOC)
#define VV_OVERWRITE_ALLOC(n, s) vv_payload_alloc((n) * (s))
#else
#define VV_OVERWRITE_ALLOC(n, s) VV_CALLOC((n), (s))
#endif
#endif
#ifndef VV_MALLOC
#define VV_MALLOC malloc
#endif
#if defined(VV_REALLOC) && !defined(VV_CALLOC)
#define VV_BUFFER_ZERO_VIA_REALLOC
#endif
#ifndef VV_CALLOC
#define VV_CALLOC calloc
#endif
#ifndef VV_COMPACT_SLOT_METADATA
# ifdef VV_REALLOC
#  define VV_COMPACT_SLOT_METADATA 0
# else
#  define VV_COMPACT_SLOT_METADATA 1
# endif
#endif
#ifndef VV_REALLOC
#define VV_REALLOC realloc
#endif
#ifndef VV_FREE
#define VV_FREE free
#endif

typedef struct vv_owner {
    uint64_t *data;
    size_t len;
#ifdef VV_OBSERVE_OWNERS
    bool issued;
    uint64_t bank, epoch;
#endif
} vv_owner;
#endif

/* Endpoint test shared by all projections of a signed-pitch window series.
   The member check and offset are separate so the footprint is loop invariant. */
static inline bool vv_byte_windows_fit(uint64_t len, uint64_t first, uint64_t width,
                                       uint64_t pitch, uint64_t rows) {
    if (!width || !rows) return true;
    if (width > len || first > len - width) return false;
    const bool back = pitch >> 63;
    const uint64_t room = back ? first : len - width - first;
    const vv_product_words travel = vv_word_product(rows - 1, back ? -pitch : pitch);
    return !travel.hi && travel.lo <= room;
}

/* Exports reject malformed host ranges before entering the worker. Keep
   that worker hot across a sequence of such checks in GCC's cost model. */
#if defined(__GNUC__) && __GNUC__ >= 9 && !defined(__clang__)
#define VV_IF_INVALID(test) if (__builtin_expect_with_probability(!!(test), 0, 1.0))
#else
#define VV_IF_INVALID(test) if (test)
#endif

/* Byte capacity of a host range, including the last address. On flat
   targets unsigned negation gives UINTPTR_MAX - base + 1 for a live
   object and zero for null. */
static inline size_t vv_byte_capacity(const void *data) {
    uintptr_t base = (uintptr_t)data;
    if (SIZE_MAX == UINTPTR_MAX && (uintptr_t)(void *)0 == 0)
        return (size_t)(0 - base);
    uintmax_t tail = UINTPTR_MAX - base;
    size_t room = tail >= SIZE_MAX ? SIZE_MAX : (size_t)tail + 1;
    return data ? room : 0;
}

static inline bool vv_byte_range_valid(const void *data, size_t len) {
    return len <= vv_byte_capacity(data);
}

/* Divide the addressable byte extent before scaling the caller's count.
   For a null or misaligned base only an empty range can be admitted. */
static inline bool vv_element_range_valid(const void *data, size_t count,
                                          size_t size, size_t alignment) {
    return count <= ((uintptr_t)data % alignment ? 0 : vv_byte_capacity(data) / size);
}

typedef struct vv_addr_range {
    uintptr_t first, last;
} vv_addr_range;

/* Nonempty live objects start above zero. The reversed empty interval thus
   misses even a live object whose last byte is UINTPTR_MAX. */
static inline bool vv_addr_range_open(vv_addr_range *range, const void *data, size_t len) {
    if (!len) {
        range->first = UINTPTR_MAX;
        range->last = 0;
        return true;
    }
    range->first = (uintptr_t)data;
    range->last = range->first + (len - 1);
    return range->first && range->first <= range->last;
}

/* Recover the endpoints of an already admitted object. */
static inline vv_addr_range vv_object_range(const void *p, size_t width) {
    uintptr_t first = (uintptr_t)p;
    vv_addr_range range = {first, first + (width - 1)};
    return range;
}

static inline bool vv_element_range_open(vv_addr_range *range, const void *data,
                                         size_t count, size_t size, size_t alignment) {
    if (!vv_element_range_valid(data, count, size, alignment)) return false;
    vv_addr_range empty = {UINTPTR_MAX, 0};
    *range = count ? vv_object_range(data, count * size) : empty;
    return true;
}

static inline bool vv_addr_ranges_overlap(vv_addr_range a, vv_addr_range b) {
    return a.first <= b.last && b.first <= a.last;
}

/* Writers form a nonempty disjoint sequence sorted by last byte. Find
   the first writer that reaches the reader, then compare its start. */
static inline bool vv_reader_apart(const vv_addr_range *writers, size_t count, vv_addr_range reader) {
    if (writers[count - 1].last < reader.first) return true;
    size_t lo = 0;
    for (size_t n = count; n > 1; n -= n / 2) {
        size_t mid = lo + n / 2;
        lo = vv_select(writers[mid - 1].last < reader.first, mid, lo);
    }
    return writers[lo].first > reader.last;
}

/* Opened ranges, writable first. Sort that nonempty prefix in place with
   gapped insertion. Empty intervals have last == 0 and sort before live ones. */
static inline bool vv_ranges_apart(vv_addr_range *ranges, size_t count, size_t writers) {
    size_t gap = 1;
    while (gap < writers / 8) gap = 8 * gap + 1;
    for (; gap; gap /= 8) {
        for (size_t i = gap; i < writers; ++i) {
            vv_addr_range item = ranges[i];
            if (ranges[i - gap].last <= item.last) continue;
            size_t j = i;
            do {
                ranges[j] = ranges[j - gap];
                j -= gap;
            } while (j >= gap && ranges[j - gap].last > item.last);
            ranges[j] = item;
        }
    }
    for (size_t i = 1; i < writers; ++i)
        if (ranges[i].first <= ranges[i - 1].last) return false;
    for (size_t i = writers; i < count; ++i)
        if (!vv_reader_apart(ranges, writers, ranges[i])) return false;
    return true;
}

#ifndef __cplusplus
/* Word spans use element counts internally and byte extents for host alias checks. */
static inline bool vv_word_span_size(const uint64_t *data, size_t count, size_t *bytes) {
    if (count > SIZE_MAX / sizeof *data || (count && (uintptr_t)data % _Alignof(uint64_t)))
        return false;
    *bytes = count * sizeof *data;
    return true;
}

/* The leading reads require element last. The word count is
   between last + 1 and the largest count convertible to a byte extent. */
static inline bool vv_word_span_required(const uint64_t *data, size_t count,
                                         uint64_t last, size_t *bytes) {
    const size_t limit = SIZE_MAX / sizeof *data;
    if (last >= limit) return false;
    const size_t first = (size_t)last + 1;
    if (count - first > limit - first || (uintptr_t)data % _Alignof(uint64_t)) return false;
    *bytes = count * sizeof *data;
    return true;
}

#endif

/* Each view is validated before a call runs. For nonempty valid ranges, the
   last byte of b is within [a, a + n + m - 1) exactly when they overlap.
   A width too large for uintptr_t makes overlap unavoidable. */
static inline bool vv_byte_ranges_overlap(const void *a, size_t n,
                                          const void *b, size_t m) {
    if (!n || !m) return false;
    uintptr_t x = (uintptr_t)a, y = (uintptr_t)b;
#ifdef __clang__
    /* Two equal power-of-two ranges aligned to their size overlap only at
       the same address. Keep the general path for unknown caller addresses. */
    bool aligned_peers = n == m && !(n & (n - 1)) && !((x | y) & (n - 1));
    if (__builtin_constant_p(aligned_peers) && aligned_peers) return a == b;
#endif
    uintptr_t tail = m - 1, width = n + tail;
    return width < n || y + tail - x < width;
}

/* Entry guards for counted Core loops. All arithmetic is in the mathematical
   word range. A false result transfers control to the original checked loop. */
enum vv_loop_relation {
    VV_LOOP_LT, VV_LOOP_LE, VV_LOOP_GT, VV_LOOP_GE, VV_LOOP_EQ, VV_LOOP_NE
};

static inline bool vv_loop_offset(uint64_t base, bool negative, uint64_t offset,
                                  uint64_t *value) {
    if (offset > (negative ? base : UINT64_MAX - base)) return false;
    *value = negative ? base - offset : base + offset;
    return true;
}

static inline bool vv_loop_count(uint64_t start, uint64_t limit, bool down,
                                 uint64_t step, bool negative_phase, uint64_t phase,
                                 enum vv_loop_relation test, bool post, uint64_t *count) {
    uint64_t first, k = 0;
    if (!vv_loop_offset(start, negative_phase, phase, &first)) return false;
    switch (test) {
    case VV_LOOP_LT:
        if (first < limit) {
            if (down) return false;
            k = 1 + (limit - first - 1) / step;
        }
        break;
    case VV_LOOP_LE:
        if (first <= limit) {
            if (down) return false;
            k = (limit - first) / step;
            if (k == UINT64_MAX) return false;
            ++k;
        }
        break;
    case VV_LOOP_GT:
        if (first > limit) {
            if (!down) return false;
            k = 1 + (first - limit - 1) / step;
        }
        break;
    case VV_LOOP_GE:
        if (first >= limit) {
            if (!down) return false;
            k = (first - limit) / step;
            if (k == UINT64_MAX) return false;
            ++k;
        }
        break;
    case VV_LOOP_EQ:
        k = first == limit;
        break;
    case VV_LOOP_NE:
        if (first != limit) {
            if (down != (first > limit)) return false;
            uint64_t distance = down ? first - limit : limit - first;
            if (distance % step) return false;
            k = distance / step;
        }
        break;
    }
    if (k > (down ? first : UINT64_MAX - first) / step || (post && k == UINT64_MAX))
        return false;
    *count = k + post;
    return *count <= (down ? start : UINT64_MAX - start) / step;
}

static inline bool vv_loop_span(uint64_t count, uint64_t extent, uint64_t width,
                                uint64_t base, bool subtract_base, uint64_t scale,
                                bool subtract_offset, uint64_t offset,
                                bool down, uint64_t step) {
    if (!count) return true;
    uint64_t first;
    if (subtract_base) {
        if (subtract_offset || (scale && base > offset / scale)) return false;
        first = offset - base * scale;
    } else {
        if (scale && base > UINT64_MAX / scale) return false;
        if (!vv_loop_offset(base * scale, subtract_offset, offset, &first)) return false;
    }
    if (first > extent || width > extent - first) return false;
    return !step || count - 1 <= (down ? first : extent - first - width) / step;
}

/* The element has no padding and every byte is initialized. Use a byte
   fill only if the compiler can fold the comparison. Otherwise retain
   the original typed stores, with no scan of a dynamic value. */
static inline int vv_fill_byte(const void *src, size_t width) {
#if VV_HAS_BUILTIN(__builtin_constant_p)
    const unsigned char *p = (const unsigned char *)src;
    const unsigned char byte = p[0];
    const uint64_t pattern = (UINT64_MAX / UINT8_MAX) * byte;
    uint64_t diff = 0;
    for (; width > sizeof pattern; p += sizeof pattern, width -= sizeof pattern) {
        uint64_t word;
        (memcpy)(&word, p, sizeof word);
        diff = diff | (word ^ pattern);
    }
    uint64_t tail = pattern;
    (memcpy)(&tail, p, width);
    bool uniform = (diff | (tail ^ pattern)) == 0;
    return __builtin_constant_p(uniform) && uniform ? byte : -1;
#else
    (void)src; (void)width;
    return -1;
#endif
}

/* With width <= n <= 2*width, the two fixed-size transfers cover every byte.
   The source and destination are disjoint. Overlapping writes copy the same bytes. */
static inline void vv_copy_ends(uint8_t *dst, const uint8_t *src, size_t n, size_t width) {
    (memcpy)(dst, src, width);
    (memcpy)(dst + n - width, src + n - width, width);
}

enum { VV_SMALL_COPY_BYTES = 64 };

/* Use fixed endpoints for short sequences and small byte extents.
   The element size is constant and count * element is representable. */
static inline void vv_copy_disjoint_elements(void *target, const void *source,
                                            size_t count, size_t element) {
    uint8_t *dst = (uint8_t *)target;
    const uint8_t *src = (const uint8_t *)source;
    size_t n = count * element;
    if (count > 16 && n > VV_SMALL_COPY_BYTES) (memcpy)(dst, src, n);
    else if (count > 32) vv_copy_ends(dst, src, n, 32 * element);
    else if (count > 16) vv_copy_ends(dst, src, n, 16 * element);
    else if (count >= 8) vv_copy_ends(dst, src, n, 8 * element);
    else if (count >= 4) vv_copy_ends(dst, src, n, 4 * element);
    else if (count >= 2) vv_copy_ends(dst, src, n, 2 * element);
    else if (count == 1) (memcpy)(dst, src, element);
}

/* Fill a complete run of identical bytes. The fixed endpoints overlap
   on short spans and write the same value to each shared byte. */
static inline void vv_fill_ends(uint8_t *dst, int byte, size_t n, size_t width) {
    (memset)(dst, byte, width);
    (memset)(dst + n - width, byte, width);
}

static inline void vv_fill_uniform(uint8_t *dst, int byte, size_t n) {
    enum { VV_FIXED_END_BYTES = VV_SMALL_COPY_BYTES / 2 };
    if (n > VV_SMALL_COPY_BYTES) (memset)(dst, byte, n);
    else if (n >= VV_FIXED_END_BYTES) vv_fill_ends(dst, byte, n, VV_FIXED_END_BYTES);
    else if (n >= 16) vv_fill_ends(dst, byte, n, 16);
    else if (n >= 8) vv_fill_ends(dst, byte, n, 8);
    else if (n >= 4) vv_fill_ends(dst, byte, n, 4);
    else if (n >= 2) vv_fill_ends(dst, byte, n, 2);
    else if (n) *dst = byte;
}

/* Keep the unit stride visible to the dispatcher and both memcpy endpoints. */
#if defined(__GNUC__) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)
__attribute__((flatten))
#endif
static inline void vv_copy_disjoint(uint8_t *dst, const uint8_t *src, size_t n) {
    vv_copy_disjoint_elements(dst, src, n, 1);
}

/* Bounds count elements of the same, fully initialized plain type.
   Leave a short or overlapping range for the original ordered loop. */
static inline bool vv_try_copy_range(void *target, size_t dn, const void *input, size_t sn,
                                     uint64_t first, uint64_t stop, size_t width) {
    if (first >= stop || stop > dn || stop > sn || stop > SIZE_MAX / width) return false;
    size_t offset = first * width, bytes = (stop - first) * width;
    uint8_t *dst = (uint8_t *)target + offset;
    const uint8_t *src = (const uint8_t *)input + offset;
    if (vv_byte_ranges_overlap(dst, bytes, src, bytes)) return false;
    vv_copy_disjoint(dst, src, bytes);
    return true;
}

static inline bool vv_try_fill_range(void *target, size_t dn, const void *value,
                                     uint64_t first, uint64_t stop, size_t width) {
    if (first >= stop || stop > dn || stop > SIZE_MAX / width) return false;
    int byte = vv_fill_byte(value, width);
    if (byte < 0) return false;
    (memset)((uint8_t *)target + first * width, byte, (stop - first) * width);
    return true;
}

/* A fitted sequence of equal-width loads and stores in execution order. */
static inline void vv_copy_ordered(uint8_t *dst, const uint8_t *src, size_t n,
                                   size_t width, bool reverse) {
    if (dst == src || !n) return;
    if (!vv_byte_ranges_overlap(dst, n, src, n)) {
        vv_copy_disjoint(dst, src, n);
        return;
    }
    if (reverse == ((uintptr_t)dst > (uintptr_t)src)) {
        (memmove)(dst, src, n);
        return;
    }

    size_t distance = reverse ? (uintptr_t)src - (uintptr_t)dst : (uintptr_t)dst - (uintptr_t)src;
    if (distance >= width) {
        /* Every dependent byte reads a completed element. The output repeats
           the first distance bytes in traversal order. Each copy reads only
           the completed prefix (suffix on a backward traversal). */
        size_t first = reverse ? n - distance : 0;
        vv_copy_disjoint(dst + first, src + first, distance);
        for (size_t done = distance; done < n; ) {
            size_t count = done < n - done ? done : n - done;
            size_t to = reverse ? n - done - count : done;
            size_t from = reverse ? n - count : 0;
            vv_copy_disjoint(dst + to, dst + from, count);
            done += count;
        }
        return;
    }

    /* An overlapping part of this element still holds its original bytes. */
    for (size_t i = 0; i < n; i += width) {
        size_t at = reverse ? n - i - width : i;
        uint8_t value[sizeof(uint64_t)];
        (memcpy)(value, src + at, width);
        (memcpy)(dst + at, value, width);
    }
}

static inline bool vv_span_open(vv_span *out, const uint64_t *data, size_t len,
                                uint64_t start, uint64_t count) {
    if (start > len || count > len - start) return false;
    out->data = count ? data + start : NULL;
    out->len = (size_t)count;
    return true;
}

static inline bool vv_slice_open(vv_slice *out, const void *data, size_t len,
                                 uint64_t start, uint64_t count, size_t stride) {
    if (start > len || count > len - start) return false;
    out->data = count ? (const unsigned char *)data + (size_t)start * stride : NULL;
    out->len = (size_t)count;
    return true;
}

/* Both slices contain initialized integers of the same type and may overlap. */
static inline bool vv_slices_equal(const vv_slice *left, const vv_slice *right, size_t width) {
    return left->len == right->len &&
        (!left->len || memcmp(left->data, right->data, left->len * width) == 0);
}

#ifndef __cplusplus
/* New owners have zeroed words. A successful empty owner needs no storage. */
static inline bool vv_owner_allocate(vv_owner *out, uint64_t words, bool overwritten) {
    if (words > SIZE_MAX / sizeof(uint64_t)) return false;
    uint64_t *data = words ? (uint64_t *)vv_allocation_result(
        overwritten ? VV_OVERWRITE_ALLOC((size_t)words, sizeof(*data))
                    : vv_payload_calloc((size_t)words, sizeof(*data))) : NULL;
    if (words && !data) return false;
    *out = (vv_owner){.data = data, .len = (size_t)words};
    return true;
}

static inline bool vv_owner_new(vv_owner *out, uint64_t words) {
    return vv_owner_allocate(out, words, false);
}

static inline bool vv_owner_overwrite(vv_owner *out, uint64_t words) {
    return vv_owner_allocate(out, words, true);
}

/* An in-bounds offset fits size_t. Keep the conversion in a function so
   even an unreachable access with a huge word literal compiles in C. */
static inline size_t vv_word_index(uint64_t offset) {
    return (size_t)offset;
}

/* Copy all initializer words before publishing the owner. */
static inline bool vv_owner_from(vv_owner *out, const uint64_t *words, size_t count) {
    uint64_t *data = NULL;
    if (count) {
        if (count > SIZE_MAX / sizeof(*data)) return false;
        size_t bytes = count * sizeof(*data);
        data = (uint64_t *)vv_allocation_result(vv_payload_alloc(bytes));
        if (!data) return false;
        vv_copy_disjoint_elements(data, words, count, sizeof *words);
    }
    *out = (vv_owner){.data = data, .len = count};
    return true;
}

static inline void vv_owner_receipt(vv_owner *owner) {
#ifdef VV_OBSERVE_OWNERS
    if (owner->issued) vive_record_receipt(owner->bank, owner->epoch);
#endif
    (void)owner;
}

static inline void vv_owner_drop(vv_owner *owner) {
    vv_owner_receipt(owner);
    VV_FREE(owner->data);
    owner->data = NULL;
    owner->len = 0;
}

/* Grow an initialized word owner in place logically. Failed growth leaves
   the old allocation live; only the newly exposed words are zeroed. */
static inline bool vv_owner_grow(vv_owner *owner, uint64_t words) {
    if (words <= owner->len) return true;
    if (words > SIZE_MAX / sizeof(uint64_t)) return false;
    size_t n = (size_t)words;
    uint64_t *data = vv_allocation_result(VV_REALLOC(owner->data, n * sizeof(*data)));
    if (!data) return false;
    memset(data + owner->len, 0, (n - owner->len) * sizeof(*data));
    owner->data = data;
    owner->len = n;
    return true;
}

/* The checked element operations maintain len; reserve changes only capacity.
   Bytes beyond len are uninitialized and must never be read or dropped. */
static inline bool vv_buffer_reserve(vv_buffer *buf, uint64_t count, size_t elem_size) {
    if (count <= buf->cap) return true;
    if (count > SIZE_MAX / elem_size) return false;
    void *data = vv_allocation_result(vv_payload_reserve(buf->data, (size_t)count * elem_size));
    if (!data) return false;
    buf->data = data;
    buf->cap = (size_t)count;
    return true;
}

/* Called with a validated all-zero element using the ordinary buffer allocator. */
static inline bool vv_buffer_zeroed(vv_buffer *out, uint64_t count, size_t stride) {
    if (count > SIZE_MAX / stride) return false;
    size_t n = (size_t)count;
    void *data = NULL;
    if (n) {
#ifdef VV_BUFFER_ZERO_VIA_REALLOC
        data = vv_allocation_result(VV_REALLOC(NULL, n * stride));
        if (data) memset(data, 0, n * stride);
#else
        data = vv_allocation_result(vv_payload_calloc(n, stride));
#endif
        if (!data) return false;
    }
    *out = (vv_buffer){data, n, n};
    return true;
}

static inline bool vv_buffer_init(vv_buffer *out, uint64_t count, size_t elem_size) {
    vv_buffer buf = {NULL, 0, 0};
    if (!vv_buffer_reserve(&buf, count, elem_size)) return false;
    *out = buf;
    return true;
}

/* [0, kept) and [read, len) own the live elements. Open, step and contiguous close
   transfer custody of the same backing allocation without growing it. */
typedef struct {
    vv_buffer storage;
    size_t kept;
    size_t read;
} vv_compact;

static inline size_t vv_compact_unread(const vv_compact *cursor) {
    return cursor->storage.len - cursor->read;
}

/* Slice indices are relative to the contiguous unread interval. */
static inline bool vv_compact_slice_open(vv_slice *out, const vv_compact *cursor,
                                         uint64_t start, uint64_t count, size_t stride) {
    if (start > vv_compact_unread(cursor)) return false;
    return vv_slice_open(out, cursor->storage.data, cursor->storage.len,
                         cursor->read + (size_t)start, count, stride);
}

/* The caller has already dropped the initialized prefix. */
static inline void vv_buffer_free(vv_buffer *buf) {
    VV_FREE(buf->data);
    buf->data = NULL;
    buf->len = buf->cap = 0;
}

/* The source ends at or before the uninitialized tail. The reservation has
   already checked cap * stride, and length changes only after the copy. */
static inline bool vv_buffer_extend_within(vv_buffer *buf, uint64_t first,
                                            uint64_t stop, size_t stride) {
    if (first > stop || stop > buf->len || stop - first > buf->cap - buf->len)
        return false;
    size_t count = (size_t)(stop - first);
    if (count) {
        unsigned char *bytes = buf->data;
        memcpy(bytes + buf->len * stride, bytes + (size_t)first * stride, count * stride);
        buf->len += count;
    }
    return true;
}

/* Only scalar elements may be copied. Validate both extents even for a no-op. */
static inline bool vv_buffer_copy_within(vv_buffer *buf, uint64_t first,
                                         uint64_t stop, uint64_t dest, size_t stride) {
    if (first > stop || stop > buf->len || dest > buf->len || stop - first > buf->len - dest)
        return false;
    if (first != stop && first != dest) {
        unsigned char *bytes = buf->data;
        memmove(bytes + (size_t)dest * stride, bytes + (size_t)first * stride,
                (size_t)(stop - first) * stride);
    }
    return true;
}

/* The initialized range and disjoint source are checked before the first write. */
static inline bool vv_buffer_copy_from_slice(vv_buffer *buf, uint64_t first, uint64_t stop,
                                              const vv_slice *source, size_t stride) {
    if (first > stop || stop > buf->len || stop - first != source->len) return false;
    if (source->len) {
        unsigned char *bytes = buf->data;
        memcpy(bytes + (size_t)first * stride, source->data, source->len * stride);
    }
    return true;
}

/* Admission excludes any source view of the exclusive destination. */
static inline bool vv_buffer_append_slice(vv_buffer *buf, const vv_slice *source, size_t stride) {
    if (source->len > buf->cap - buf->len) return false;
    if (source->len) {
        unsigned char *bytes = buf->data;
        memcpy(bytes + buf->len * stride, source->data, source->len * stride);
        buf->len += source->len;
    }
    return true;
}

/* The live prefix owns every element. The floor never enlarges the buffer. */
static inline size_t vv_buffer_shrink_target(const vv_buffer *buf, uint64_t floor) {
    if (floor >= buf->cap) return buf->cap;
    return floor > buf->len ? (size_t)floor : buf->len;
}

static inline bool vv_buffer_shrink_to(vv_buffer *buf, uint64_t floor, size_t stride) {
    size_t target = vv_buffer_shrink_target(buf, floor);
    if (target == buf->cap) return true;
    if (!target) {
        vv_buffer_free(buf);
        return true;
    }
    void *data = vv_allocation_result(VV_REALLOC(buf->data, target * stride));
    if (!data) return false;
    buf->data = data;
    buf->cap = target;
    return true;
}

/* A circular interval occupies at most two physical runs. Removing an entry
   can split one run. Further fragmentation materializes the original flags
   in the same allocation. Membership, enumeration and drop order remain
   physical-index ordered. The byte region need not be aligned for size_t. */
enum { VV_MAX_RUNS = 3, VV_RUN_BYTES = 1 + 2 * VV_MAX_RUNS * sizeof(size_t) };
typedef struct { size_t lo, hi; } vv_live_run;

static inline unsigned vv_run_count(const unsigned char *p, size_t cap) {
    return cap >= VV_RUN_BYTES && p[0] >= 2 ? (unsigned)(p[0]-1) : 0;
}
static inline vv_live_run vv_run_read(const unsigned char *p, unsigned i) {
    vv_live_run r;
    memcpy(&r.lo, p+1+(2*i)*sizeof(size_t), sizeof(size_t));
    memcpy(&r.hi, p+1+(2*i+1)*sizeof(size_t), sizeof(size_t));
    return r;
}
static inline void vv_runs_write(unsigned char *p, const vv_live_run *runs, unsigned n) {
    p[0] = (unsigned char)(2+n);
    for (unsigned i=0; i<n; ++i) {
        memcpy(p+1+(2*i)*sizeof(size_t), &runs[i].lo, sizeof(size_t));
        memcpy(p+1+(2*i+1)*sizeof(size_t), &runs[i].hi, sizeof(size_t));
    }
}

/* The return tag is 0 for flags and 1+number_of_intervals otherwise. */
static inline void vv_occupancy_grow(unsigned char *to, unsigned char *from,
                                     size_t old, size_t cap, bool compact) {
    unsigned tag = vv_run_count(from, old);
    if (tag) {
        memmove(to, from, 1+(tag-1)*2*sizeof(size_t));
        return;
    }
    if (compact && old < VV_RUN_BYTES && cap >= VV_RUN_BYTES) {
        vv_live_run runs[VV_MAX_RUNS];
        unsigned n = 0;
        size_t i = 0;
        while (i < old) {
            if (!from[i]) { ++i; continue; }
            if (n == VV_MAX_RUNS) break;
            size_t first = i++;
            while (i < old && from[i]) ++i;
            runs[n++] = (vv_live_run){first,i};
        }
        if (i == old) { vv_runs_write(to, runs, n); return; }
    }
    if (old) memmove(to, from, old);
    memset(to+old, 0, cap-old);
}

static inline bool vv_occupancy_range(const unsigned char *p, size_t cap,
                                      size_t lo, size_t hi, bool live) {
    if (lo == hi) return true;
    unsigned tag = vv_run_count(p, cap);
    if (!tag) return hi-lo == 1 ? (p[lo] != 0) == live :
        memchr(p+lo, !live, hi-lo) == NULL;
    for (unsigned i=0; i+1<tag; ++i) {
        vv_live_run r = vv_run_read(p,i);
        if (r.lo >= hi) break;
        if (r.hi > lo) return live && r.lo <= lo && hi <= r.hi;
    }
    return !live;
}

/* Insertion into a vacant interval merges adjacent neighbours. Removing an
   occupied interval splits its containing run. A move is the difference
   followed by the union of its two exposed ends. */
static inline void vv_occupancy_set(unsigned char *p, size_t cap,
                                    size_t lo, size_t hi, bool live) {
    unsigned tag = vv_run_count(p,cap);
    if (!tag) { memset(p+lo,live,hi-lo); return; }
    vv_live_run next[VV_MAX_RUNS+1];
    unsigned n=0;
    bool pending=live;
    for (unsigned i=0; i+1<tag; ++i) {
        vv_live_run r=vv_run_read(p,i);
        if (live) {
            if (pending && r.hi >= lo && r.lo <= hi) {
                if (r.lo < lo) lo=r.lo;
                if (r.hi > hi) hi=r.hi;
                continue;
            }
            if (pending && hi < r.lo) { next[n++]=(vv_live_run){lo,hi}; pending=false; }
            next[n++]=r;
        } else if (r.hi <= lo || r.lo >= hi) next[n++]=r;
        else {
            if (r.lo < lo) next[n++]=(vv_live_run){r.lo,lo};
            if (hi < r.hi) next[n++]=(vv_live_run){hi,r.hi};
        }
    }
    if (pending) next[n++]=(vv_live_run){lo,hi};
    if (n <= VV_MAX_RUNS) { vv_runs_write(p,next,n); return; }
    memset(p,0,cap);
    for (unsigned i=0;i<n;++i) memset(p+next[i].lo,1,next[i].hi-next[i].lo);
}

static inline uint64_t vv_runs_find(const unsigned char *p,unsigned tag,
                                    uint64_t start,uint64_t limit) {
    for (unsigned i=0; i+1<tag; ++i) {
        vv_live_run r=vv_run_read(p,i);
        if (r.hi > start && r.lo < limit) return r.lo > start ? r.lo : start;
    }
    return limit;
}

static inline uint64_t vv_runs_mask(const unsigned char *p,unsigned tag,
                                    size_t start,size_t end) {
    uint64_t result=0;
    for (unsigned i=0; i+1<tag; ++i) {
        vv_live_run r=vv_run_read(p,i);
        size_t lo = r.lo > start ? r.lo : start, hi = r.hi < end ? r.hi : end;
        if (lo < hi) result |= (UINT64_MAX >> (64-(hi-lo))) << (lo-start);
    }
    return result;
}

/* Only the flags need initialization. The element array comes first so it
   keeps the allocator's alignment; the byte flags need no extra padding. */
static inline bool vv_slots_reserve_mode(vv_slots *slots, uint64_t count, size_t elem_size, bool compact) {
    if (count <= slots->cap) return true;
    if (elem_size == SIZE_MAX || count > SIZE_MAX / (elem_size + 1)) return false;
    size_t n = (size_t)count, old = slots->cap;
    unsigned char *data = vv_allocation_result(VV_REALLOC(slots->data, n * (elem_size + 1)));
    if (!data) return false;
    unsigned char *used = data + n * elem_size;
    if (compact) vv_occupancy_grow(used, data + old * elem_size, old, n, true);
    else {
        memmove(used, data + old * elem_size, old);
        memset(used + old, 0, n - old);
    }
    slots->data = data;
    slots->used = used;
    slots->cap = n;
    return true;
}

static inline bool vv_slots_reserve(vv_slots *s, uint64_t count, size_t stride) {
    return vv_slots_reserve_mode(s,count,stride,false);
}
static inline bool vv_slots_reserve_runs(vv_slots *s, uint64_t count, size_t stride) {
    return vv_slots_reserve_mode(s,count,stride,VV_COMPACT_SLOT_METADATA);
}

/* A zero-capacity store is ready to publish even if the native compiler
   keeps reservation out of line. */
static inline bool vv_slots_init_mode(vv_slots *out, uint64_t count, size_t stride, bool compact) {
    vv_slots slots = {NULL, NULL, 0, 0};
    if (count && !vv_slots_reserve_mode(&slots, count, stride, compact)) return false;
    *out = slots;
    return true;
}

static inline bool vv_slots_init_runs(vv_slots *out, uint64_t count, size_t stride) {
    return vv_slots_init_mode(out, count, stride, VV_COMPACT_SLOT_METADATA);
}
static inline bool vv_slots_init(vv_slots *out, uint64_t count, size_t stride) {
    return vv_slots_init_mode(out, count, stride, false);
}

/* A destination arena uses byte membership until the last borrower joins.
   Reservation and publication both exclude further claims. Worker return
   and join order the payload writes before the first possible reader.
   Only cancellation needs to change the byte again. */
static inline bool vv_destination_claim(const vv_slots *arena, uint64_t index, size_t *ticket) {
    unsigned char vacant = 0;
    if (index >= arena->cap ||
        !__atomic_compare_exchange_n(&arena->used[index], &vacant, 1, false,
                                     __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) return false;
    *ticket = (size_t)index;
    return true;
}

static inline void vv_destination_cancel(const vv_slots *arena, size_t ticket) {
    __atomic_store_n(&arena->used[ticket], 0, __ATOMIC_RELEASE);
}

static inline vv_slots vv_destinations_finish(vv_slots arena) {
    for (size_t i = 0; i < arena.cap; ++i) arena.len += arena.used[i];
    return arena;
}

static inline bool vv_slots_vacant(const vv_slots *s, uint64_t i) {
    return i < s->cap && !s->used[i];
}

/* A put/take can commit membership together with its test because the
   following typed move cannot refuse. Extending either end of a single
   run changes one endpoint. Only a split or merge normalizes the run set. */
static inline bool vv_slots_change_one(vv_slots *s, size_t i, bool put) {
    if (i >= s->cap) return false;
    unsigned char *p = s->used;
    unsigned tag = VV_COMPACT_SLOT_METADATA ? vv_run_count(p, s->cap) : 0;
    if (!tag) {
        if ((p[i] != 0) == put) return false;
        p[i] = put;
    } else if (tag == 1) {
        if (!put) return false;
        vv_live_run only = {i,i+1};
        vv_runs_write(p,&only,1);
    } else {
        /* For a wrapped interval the two physical endpoints are independent.
           Merging two neighbouring runs uses the general transition. */
        for (unsigned j = 0; j + 1 < tag; ++j) {
            vv_live_run r = vv_run_read(p,j);
            unsigned char *bounds = p+1+2*j*sizeof(size_t);
            if (i >= r.lo && i < r.hi) {
                if (put) return false;
                if (r.hi-r.lo > 1 && (i == r.lo || i+1 == r.hi)) {
                    if (i == r.lo) { ++r.lo; memcpy(bounds,&r.lo,sizeof(size_t)); }
                    else { --r.hi; memcpy(bounds+sizeof(size_t),&r.hi,sizeof(size_t)); }
                    goto done;
                }
                break;
            }
            if (put && i+1 == r.lo && (!j || vv_run_read(p,j-1).hi != i)) {
                memcpy(bounds,&i,sizeof(size_t));
                goto done;
            }
            if (put && i == r.hi && (j+2 == tag || vv_run_read(p,j+1).lo != i+1)) {
                ++r.hi;
                memcpy(bounds+sizeof(size_t),&r.hi,sizeof(size_t));
                goto done;
            }
        }
        if (vv_occupancy_range(p,s->cap,i,i+1,true) == put) return false;
        vv_occupancy_set(p,s->cap,i,i+1,put);
    }
done:
    if (put) ++s->len; else --s->len;
    return true;
}

static inline bool vv_slots_has_runs(const vv_slots *s, uint64_t i) {
    return i < s->cap && vv_occupancy_range(s->used,s->cap,i,i+1,true);
}

#endif /* !__cplusplus */

static inline bool vv_slots_has(const vv_slots *s, uint64_t i) {
    return i < s->cap && s->used[i];
}

#ifdef VV_LITTLE_WORD
#define VV_FIRST_NONZERO_BYTE(bits) (vv_ctz64(VV_LITTLE_WORD(64, (bits))) / 8)

/* Convert the first differing bit to its byte offset in memory order. */
static inline bool vv_byte_word_mismatch(const uint8_t *data, uint64_t pos, size_t width,
                                        uint64_t fill, uint64_t *at) {
    uint64_t word = fill;
    (memcpy)(&word, data + pos, width);
    if (word == fill) return false;
    *at = pos + VV_FIRST_NONZERO_BYTE(word ^ fill);
    return true;
}
#endif

/* Find the first differing byte of a nonempty fitted view. */
static inline bool vv_byte_mismatch(const uint8_t *data, uint64_t n, uint64_t value, uint64_t *at) {
    if (*data != value) {
        *at = 0;
        return true;
    }
#ifdef VV_LITTLE_WORD
    const uint64_t fill = value * UINT64_C(0x0101010101010101);
    if (n < 8) {
        if (n < 4) return n >= 2 && vv_byte_word_mismatch(data, n - 2, 2, fill, at);
        if (n <= 5) return vv_byte_word_mismatch(data, n - 4, 4, fill, at);
        return vv_byte_word_mismatch(data, 0, 4, fill, at) ||
               vv_byte_word_mismatch(data, n - 4, 4, fill, at);
    }
    uint64_t pos = 1;
    while (n - pos >= 16) {
        if (vv_byte_word_mismatch(data, pos, 8, fill, at) ||
            vv_byte_word_mismatch(data, pos + 8, 8, fill, at)) return true;
        pos += 16;
    }
    /* Any leading bytes of the final overlapping word already match. */
    if (n == pos) return false;
    uint64_t last = n - 8;
    if (pos < last && vv_byte_word_mismatch(data, pos, 8, fill, at)) return true;
    return vv_byte_word_mismatch(data, last, 8, fill, at);
#else
    for (uint64_t pos = 1; pos < n; ++pos) {
        if (data[pos] != value) {
            *at = pos;
            return true;
        }
    }
    return false;
#endif
}

/* Return the first occupied index in [start, limit), or the caller's limit.
   The occupancy bytes are 0 or 1, separate from the element storage. */
static inline uint64_t vv_slots_find(const vv_slots *s, uint64_t start, uint64_t limit) {
    uint64_t end = limit < s->cap ? limit : s->cap;
    if (start >= end) return limit;
    if (s->used[start]) return start;
#ifdef VV_LITTLE_WORD
    while (end - start >= sizeof(uint64_t)) {
        uint64_t word;
        (memcpy)(&word, s->used + start, sizeof(word));
        if (word) return start + VV_FIRST_NONZERO_BYTE(word);
        start += sizeof(word);
    }
#endif
    while (start < end && !s->used[start]) ++start;
    return start < end ? start : limit;
}

#undef VV_FIRST_NONZERO_BYTE

static inline uint64_t vv_slots_mask(const vv_slots *s, uint64_t start) {
    if (start >= s->cap) return 0;
    uint64_t n = s->cap - start;
    return vv_pack_flags(s->used + start, n < 64 ? n : 64);
}

#ifndef __cplusplus
static inline bool vv_slots_vacant_runs(const vv_slots *s, uint64_t i) {
    return i < s->cap && vv_occupancy_range(s->used,s->cap,i,i+1,false);
}

static inline uint64_t vv_slots_find_runs(const vv_slots *s, uint64_t start, uint64_t limit) {
    if (start >= limit || start >= s->cap) return limit;
    unsigned tag = vv_run_count(s->used, s->cap);
    return tag ? vv_runs_find(s->used, tag, start, limit) : vv_slots_find(s, start, limit);
}
static inline uint64_t vv_slots_mask_runs(const vv_slots *s, uint64_t start) {
    if (start >= s->cap) return 0;
    unsigned tag = vv_run_count(s->used, s->cap);
    size_t count = s->cap-start < 64 ? s->cap-start : 64;
    return tag ? vv_runs_mask(s->used, tag, start, start+count) : vv_slots_mask(s, start);
}

/* Move opaque residents without copying their custody. The overlapping
   portion remains occupied and only the two exposed ends change flags. */
static inline bool vv_slots_move_within_mode(vv_slots *s, uint64_t first, uint64_t stop,
                                            uint64_t dest, size_t stride, bool runs) {
    if (first > stop || stop > s->cap || dest > s->cap || stop - first > s->cap - dest)
        return false;
    size_t count = (size_t)(stop - first);
    if (!count) return true;
    unsigned char *data = s->data;
    /* Distinct slots cannot overlap. Copy one resident at its known stride. */
    if (!runs && count == 1 && first != dest) {
        if (!s->used[first] || s->used[dest] == 1) return false;
        memcpy(data + dest * stride, data + first * stride, stride);
        s->used[first] = 0;
        s->used[dest] = 1;
        return true;
    }
    if (runs ? !vv_occupancy_range(s->used, s->cap, first, stop, true) :
               memchr(s->used + first, 0, stop - first) != NULL) return false;
    if (first == dest) return true;
    size_t distance = first < dest ? dest - first : first - dest;
    size_t exposed = distance < count ? distance : count;
    size_t incoming = dest < first ? dest : dest + count - exposed;
    size_t outgoing = dest < first ? stop - exposed : first;
    if (runs ? !vv_occupancy_range(s->used, s->cap, incoming, incoming+exposed, false) :
               memchr(s->used + incoming, 1, exposed) != NULL) return false;
    memmove(data + dest * stride, data + first * stride, count * stride);
    if (runs) {
        vv_occupancy_set(s->used, s->cap, outgoing, outgoing+exposed, false);
        vv_occupancy_set(s->used, s->cap, incoming, incoming+exposed, true);
    } else {
        memset(s->used + outgoing, 0, exposed);
        memset(s->used + incoming, 1, exposed);
    }
    return true;
}

/* The ranges are disjoint and have equal size. Copying fixed-size blocks
   lets the compiler exchange several opaque residents at a time. */
static inline void vv_swap_byte_blocks(unsigned char *restrict a, unsigned char *restrict b, size_t n) {
    unsigned char temp[256];
    while (n >= sizeof(temp)) {
        memcpy(temp, a, sizeof(temp));
        memcpy(a, b, sizeof(temp));
        memcpy(b, temp, sizeof(temp));
        a += sizeof(temp);
        b += sizeof(temp);
        n -= sizeof(temp);
    }
    if (n) {
        memcpy(temp, a, n);
        memcpy(a, b, n);
        memcpy(b, temp, n);
    }
}

/* Rotate two initialized runs. Occupancy and owner identities stay with
   the same backing, and all refusal checks precede the first byte move. */
static inline bool vv_slots_rotate_mode(vv_slots *s, uint64_t first, uint64_t cut,
                                        uint64_t stop, size_t stride, bool runs) {
    if (first > cut || cut > stop || stop > s->cap) return false;
    if (first == stop) return true;
    if (runs ? !vv_occupancy_range(s->used, s->cap, first, stop, true) :
               memchr(s->used + first, 0, stop - first) != NULL) return false;
    if (cut == first || cut == stop) return true;
    unsigned char *start = (unsigned char *)s->data + first * stride;
    size_t left = (cut-first) * stride, right = (stop-cut) * stride;
    unsigned char temp[256];
    while (left > sizeof(temp) && right > sizeof(temp)) {
        if (left <= right) {
            vv_swap_byte_blocks(start, start + left, left);
            start += left;
            right -= left;
        } else {
            vv_swap_byte_blocks(start + left - right, start + left, right);
            left -= right;
        }
    }
    if (!left || !right) return true;
    if (left <= right) {
        memcpy(temp, start, left);
        memmove(start, start + left, right);
        memcpy(start + right, temp, left);
    } else {
        memcpy(temp, start + left, right);
        memmove(start + right, start, left);
        memcpy(start, temp, right);
    }
    return true;
}

static inline bool vv_slots_move_within(vv_slots *s, uint64_t first, uint64_t stop, uint64_t dest, size_t stride) {
    return vv_slots_move_within_mode(s, first, stop, dest, stride, false);
}
static inline bool vv_slots_move_within_runs(vv_slots *s, uint64_t first, uint64_t stop, uint64_t dest, size_t stride) {
    return vv_slots_move_within_mode(s, first, stop, dest, stride, true);
}
static inline bool vv_slots_rotate(vv_slots *s, uint64_t first, uint64_t cut, uint64_t stop, size_t stride) {
    return vv_slots_rotate_mode(s, first, cut, stop, stride, false);
}
static inline bool vv_slots_rotate_runs(vv_slots *s, uint64_t first, uint64_t cut, uint64_t stop, size_t stride) {
    return vv_slots_rotate_mode(s, first, cut, stop, stride, true);
}

/* Generated typed moves call these after checking the source or destination. */
static inline void vv_slots_occupy_runs(vv_slots *s, size_t i) {
    vv_occupancy_set(s->used,s->cap,i,i+1,true);
    ++s->len;
}

static inline void vv_slots_vacate_runs(vv_slots *s, size_t i) {
    vv_occupancy_set(s->used,s->cap,i,i+1,false);
    --s->len;
}

static inline void vv_slots_occupy(vv_slots *s, size_t i) {
    s->used[i] = 1;
    ++s->len;
}
static inline void vv_slots_vacate(vv_slots *s, size_t i) {
    s->used[i] = 0;
    --s->len;
}

/* The caller has already dropped every occupied element. */
static inline void vv_slots_free(vv_slots *s) {
    VV_FREE(s->data);
    s->data = NULL;
    s->used = NULL;
    s->len = s->cap = 0;
}

#endif /* !__cplusplus */
#endif
