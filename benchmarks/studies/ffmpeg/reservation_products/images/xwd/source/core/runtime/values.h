#ifndef VIVE_VALUES_H
#define VIVE_VALUES_H

#include <stdbool.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "allocation.h"

#if defined(__GNUC__) || defined(__clang__)
#define VV_ALWAYS_INLINE static inline __attribute__((always_inline))
#else
#define VV_ALWAYS_INLINE static inline
#endif

/* A fixed-size memcpy can use a host word when its byte order is known. */
#ifdef __has_builtin
#if __has_builtin(__builtin_bswap16) && __has_builtin(__builtin_bswap32) && __has_builtin(__builtin_bswap64)
#define VV_SWAP_WORD(bits, value) __builtin_bswap##bits(value)
#endif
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

static inline uint64_t vv_select(bool test, uint64_t yes, uint64_t no) {
#ifdef __clang__
    return __builtin_unpredictable(test) ? yes : no;
#else
    return test ? yes : no;
#endif
}

/* Untimed tests can supply allocators with the same signatures as libc. */
#ifndef VV_MALLOC
#define VV_MALLOC malloc
#endif
#ifndef VV_CALLOC
#define VV_CALLOC calloc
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
} vv_owner;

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

/* The host supplies live objects of the declared extent. Check the flat
   address ranges before entering Vive, without forming past-the-end pointers. */
static inline bool vv_byte_range_valid(const void *data, size_t len) {
    return !len || (data && len - 1 <= UINTPTR_MAX - (uintptr_t)data);
}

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

/* Each view is validated before a call runs. For nonempty valid ranges, the
   last byte of b is within [a, a + n + m - 1) exactly when they overlap.
   A width too large for uintptr_t makes overlap unavoidable. */
static inline bool vv_byte_ranges_overlap(const void *a, size_t n,
                                          const void *b, size_t m) {
    if (!n || !m) return false;
    uintptr_t x = (uintptr_t)a, y = (uintptr_t)b;
    uintptr_t tail = m - 1, width = n + tail;
    return width < n || y + tail - x < width;
}

/* The source and destination have disjoint live ranges. Two end copies cover
   small lengths without reading or writing beyond either view. */
static inline void vv_copy_disjoint(uint8_t *dst, const uint8_t *src, size_t n) {
    if (n > 16) { (memcpy)(dst, src, n); return; }
    if (n >= 8) { (memcpy)(dst, src, 8); (memcpy)(dst + n - 8, src + n - 8, 8); return; }
    if (n >= 4) { (memcpy)(dst, src, 4); (memcpy)(dst + n - 4, src + n - 4, 4); return; }
    if (n >= 2) { (memcpy)(dst, src, 2); (memcpy)(dst + n - 2, src + n - 2, 2); return; }
    if (n == 1) *dst = *src;
}

/* The checked map supplies disjoint, equal-length views of complete fields.
   Small reverse maps can use SSSE3 on supported x86 processors. */
#if (defined(__x86_64__) || defined(__i386__)) && (defined(__clang__) || defined(__GNUC__))
/* Three 16-byte outputs reverse sixteen packed three-byte elements without
   speculative reads. Each output selects lanes from two adjacent source
   vectors. The starts and masks are constant in each instantiation. */
#if defined(__clang__) || __GNUC__ >= 12
typedef uint8_t vv_reverse_vec16 __attribute__((vector_size(16)));
#define VV_REV3_SOURCE(p) ((15 - (p) / 3) * 3 + (p) % 3)
#define VV_REV3_BASE(b) ((b) == 0 ? 16 : (b) == 1 ? 15 : 0)
#define VV_REV3_INDEX(b, n) (VV_REV3_SOURCE(16 * (b) + (n)) - VV_REV3_BASE(b))
#define VV_REVERSE_TRIPLES(b) do { \
    vv_reverse_vec16 a, c, group; \
    (memcpy)(&a, start + VV_REV3_BASE(b), 16); \
    (memcpy)(&c, start + VV_REV3_BASE(b) + 16, 16); \
    group = __builtin_shufflevector(a, c, \
        VV_REV3_INDEX(b, 0), VV_REV3_INDEX(b, 1), VV_REV3_INDEX(b, 2), VV_REV3_INDEX(b, 3), \
        VV_REV3_INDEX(b, 4), VV_REV3_INDEX(b, 5), VV_REV3_INDEX(b, 6), VV_REV3_INDEX(b, 7), \
        VV_REV3_INDEX(b, 8), VV_REV3_INDEX(b, 9), VV_REV3_INDEX(b,10), VV_REV3_INDEX(b,11), \
        VV_REV3_INDEX(b,12), VV_REV3_INDEX(b,13), VV_REV3_INDEX(b,14), VV_REV3_INDEX(b,15)); \
    (memcpy)(dst + i + 16 * (b), &group, 16); \
} while (0)
#endif
static __attribute__((target("ssse3"))) void vv_reverse_small_ssse3(
        uint8_t *__restrict__ dst, const uint8_t *__restrict__ src, size_t n, size_t width) {
    if (width == 1) {
        for (size_t i = 0; i < n; ++i)
            dst[i] = src[n - 1 - i];
    } else if (width == 2) {
        for (size_t i = 0; i < n; i += 2)
            (memcpy)(dst + i, src + (n - i - 2), 2);
    } else {
        size_t i = 0;
#ifdef VV_REVERSE_TRIPLES
        for (; n - i >= 48; i += 48) {
            const uint8_t *start = src + n - i - 48;
            VV_REVERSE_TRIPLES(0);
            VV_REVERSE_TRIPLES(1);
            VV_REVERSE_TRIPLES(2);
        }
#endif
        for (; i < n; i += 3)
            (memcpy)(dst + i, src + (n - i - 3), 3);
    }
}
#undef VV_REVERSE_TRIPLES
#undef VV_REV3_SOURCE
#undef VV_REV3_BASE
#undef VV_REV3_INDEX
#endif

static inline bool vv_reverse_small(uint8_t *dst, const uint8_t *src, size_t n, size_t width) {
#if (defined(__x86_64__) || defined(__i386__)) && (defined(__clang__) || defined(__GNUC__))
    if (__builtin_cpu_supports("ssse3")) {
        vv_reverse_small_ssse3(dst, src, n, width);
        return true;
    }
#else
    (void)dst; (void)src; (void)n; (void)width;
#endif
    return false;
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

typedef struct vv_buffer {
    void *data;
    size_t len, cap;
} vv_buffer;

/* New owners have zeroed words. A successful empty owner needs no storage. */
static inline bool vv_owner_new(vv_owner *out, uint64_t words) {
    if (words > SIZE_MAX / sizeof(uint64_t)) return false;
    uint64_t *data = words
        ? (uint64_t *)vv_allocation_result(VV_CALLOC((size_t)words, sizeof(*data))) : NULL;
    if (words && !data) return false;
    out->data = data;
    out->len = (size_t)words;
    return true;
}

/* Copy all initializer words before publishing the owner. */
static inline bool vv_owner_from(vv_owner *out, const uint64_t *words, size_t count) {
    uint64_t *data = NULL;
    if (count) {
        if (count > SIZE_MAX / sizeof(*data)) return false;
        size_t bytes = count * sizeof(*data);
        data = (uint64_t *)vv_allocation_result(VV_MALLOC(bytes));
        if (!data) return false;
        memcpy(data, words, bytes);
    }
    out->data = data;
    out->len = count;
    return true;
}

static inline void vv_owner_drop(vv_owner *owner) {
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
    void *data = vv_allocation_result(VV_REALLOC(buf->data, (size_t)count * elem_size));
    if (!data) return false;
    buf->data = data;
    buf->cap = (size_t)count;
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

/* The caller has already dropped the initialized prefix. */
static inline void vv_buffer_free(vv_buffer *buf) {
    VV_FREE(buf->data);
    buf->data = NULL;
    buf->len = buf->cap = 0;
}

typedef struct vv_slots {
    void *data;
    unsigned char *used;
    size_t len, cap;
} vv_slots;

/* Only the flags need initialization. The element array comes first so it
   keeps the allocator's alignment; the byte flags need no extra padding. */
static inline bool vv_slots_reserve(vv_slots *slots, uint64_t count, size_t elem_size) {
    if (count <= slots->cap) return true;
    if (elem_size == SIZE_MAX || count > SIZE_MAX / (elem_size + 1)) return false;
    size_t n = (size_t)count, old = slots->cap;
    unsigned char *data = vv_allocation_result(VV_REALLOC(slots->data, n * (elem_size + 1)));
    if (!data) return false;
    unsigned char *used = data + n * elem_size;
    memmove(used, data + old * elem_size, old);
    memset(used + old, 0, n - old);
    slots->data = data;
    slots->used = used;
    slots->cap = n;
    return true;
}

static inline bool vv_slots_init(vv_slots *out, uint64_t count, size_t elem_size) {
    vv_slots slots = {NULL, NULL, 0, 0};
    if (!vv_slots_reserve(&slots, count, elem_size)) return false;
    *out = slots;
    return true;
}

static inline bool vv_slots_has(const vv_slots *s, uint64_t i) {
    return i < s->cap && s->used[i];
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
        memcpy(&word, s->used + start, sizeof(word));
        if (word) return start + vv_ctz64(VV_LITTLE_WORD(64, word)) / 8;
        start += sizeof(word);
    }
#endif
    while (start < end && !s->used[start]) ++start;
    return start < end ? start : limit;
}

/* Each occupancy byte is 0 or 1. Pack up to 64 consecutive flags into a word. */
static inline uint64_t vv_slots_mask(const vv_slots *s, uint64_t start) {
    if (start >= s->cap) return 0;
    uint64_t n = s->cap - start;
    if (n > 64) n = 64;
    const unsigned char *used = s->used + start;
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

static inline bool vv_slots_vacant(const vv_slots *s, uint64_t i) {
    return i < s->cap && !s->used[i];
}

/* Generated typed moves call these after checking the source or destination. */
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

#endif
