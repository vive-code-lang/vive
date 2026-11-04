#ifndef VIVE_CORE_H
#define VIVE_CORE_H

#include <stdbool.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "allocation.h"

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

/* x86 rotates byte, halfword and word lanes directly. AArch64 starts at 32 bits. */
#if defined(__i386__) || defined(__x86_64__)
#define VV_DIRECT_ROTATE(width) 1
#elif defined(__aarch64__)
#define VV_DIRECT_ROTATE(width) ((width) == 32)
#else
#define VV_DIRECT_ROTATE(width) 0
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

typedef struct { uint64_t hi, lo; } vv_product_words;

static inline vv_product_words vv_word_product(uint64_t a, uint64_t b) {
#if defined(__SIZEOF_INT128__)
    const __uint128_t full = (__uint128_t)a * b;
    return (vv_product_words){(uint64_t)(full >> 64), (uint64_t)full};
#else
    const uint64_t al = (uint32_t)a, bl = (uint32_t)b;
    const uint64_t ah = a >> 32, bh = b >> 32;
    const uint64_t ll = al * bl, hl = ah * bl, lh = al * bh;
    const uint64_t carry = (ll >> 32) + (uint32_t)hl + (uint32_t)lh;
    return (vv_product_words){ah * bh + (hl >> 32) + (lh >> 32) + (carry >> 32),
                              (carry << 32) | (uint32_t)ll};
#endif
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

/* Untimed tests can supply allocators with the same signatures as libc. */
/* Custom allocators retain their zero-allocation hook unless they explicitly
   supply an equivalent allocation attempt for a completely overwritten owner. */
#ifndef VV_OVERWRITE_ALLOC
#if !defined(VV_MALLOC) && !defined(VV_CALLOC)
#define VV_OVERWRITE_ALLOC(n, s) malloc((n) * (s))
#else
#define VV_OVERWRITE_ALLOC(n, s) VV_CALLOC((n), (s))
#endif
#endif
#ifndef VV_MALLOC
#define VV_MALLOC malloc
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

typedef struct vv_addr_range {
    uintptr_t first, last;
} vv_addr_range;

/* Nonempty live objects start above zero. The reversed empty interval thus
   misses even a live object whose last byte is UINTPTR_MAX. */
static inline bool vv_addr_range_open(vv_addr_range *range, const void *data, size_t len) {
    if (!len) {
        *range = (vv_addr_range){ UINTPTR_MAX, 0 };
        return true;
    }
    range->first = (uintptr_t)data;
    range->last = range->first + (len - 1);
    return range->first && range->first <= range->last;
}

static inline bool vv_addr_ranges_overlap(vv_addr_range a, vv_addr_range b) {
    return a.first <= b.last && b.first <= a.last;
}

/* Measured downstream profiles for scalar permutation loops. A target
   outside the calibration families uses the cross-target minimax price. */
#if defined(__apple_build_version__) && __clang_major__ == 21 && defined(__aarch64__) && defined(__ARM_FEATURE_SME2)
#define VV_APPLE_CLANG_SME2 1
#define VV_TRANSPOSE_TILE(arm, x86, portable) (arm)
#elif defined(__linux__) && defined(__clang__) && __clang_major__ == 18 && defined(__x86_64__) && defined(__AVX512F__)
#define VV_X86_TRANSPOSE_PAIRS 1
#define VV_TRANSPOSE_TILE(arm, x86, portable) (x86)
#else
#define VV_TRANSPOSE_TILE(arm, x86, portable) (portable)
#endif

#ifdef VV_X86_TRANSPOSE_PAIRS
/* The checked plan supplies disjoint views, byte strides and a rectangle
   whose addresses fit. Keep two adjacent words from each input stream in
   registers. Only the final row and column require individual copies. */
static inline void vv_transpose_word_pairs(const uint8_t *restrict src, size_t src_stride,
        uint8_t *restrict dst, size_t dst_stride, size_t rows, size_t cols, size_t panel) {
    const size_t full_rows = rows - rows % 2, full_cols = cols - cols % 2;
    for (size_t start = 0, stop; start < full_cols; start = stop) {
        stop = full_cols - start < panel ? full_cols : start + panel;
        #pragma clang loop unroll(disable)
        for (size_t r = 0; r < full_rows; r += 2) {
            #pragma clang loop unroll(disable)
            for (size_t c = start; c < stop; c += 2) {
                const uint8_t *in = src + r * 8 + c * src_stride;
                uint8_t *out = dst + r * dst_stride + c * 8;
                uint64_t a[2], b[2];
                (memcpy)(a, in, sizeof a);
                (memcpy)(b, in + src_stride, sizeof b);
                const uint64_t first[] = {a[0], b[0]}, second[] = {a[1], b[1]};
                (memcpy)(out, first, sizeof first);
                (memcpy)(out + dst_stride, second, sizeof second);
            }
        }
    }
    if (cols != full_cols) {
        for (size_t i = 0; i < full_rows; ++i)
            (memcpy)(dst + i * dst_stride + full_cols * 8, src + i * 8 + full_cols * src_stride, 8);
    }
    if (rows != full_rows) {
        for (size_t c = 0; c < cols; ++c)
            (memcpy)(dst + full_rows * dst_stride + c * 8, src + full_rows * 8 + c * src_stride, 8);
    }
}
#endif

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

/* The source and destination have disjoint live ranges. Two end copies cover
   small lengths without reading or writing beyond either view. */
static inline void vv_copy_disjoint(uint8_t *dst, const uint8_t *src, size_t n) {
    if (n > 16) { (memcpy)(dst, src, n); return; }
    if (n >= 8) { (memcpy)(dst, src, 8); (memcpy)(dst + n - 8, src + n - 8, 8); return; }
    if (n >= 4) { (memcpy)(dst, src, 4); (memcpy)(dst + n - 4, src + n - 4, 4); return; }
    if (n >= 2) { (memcpy)(dst, src, 2); (memcpy)(dst + n - 2, src + n - 2, 2); return; }
    if (n == 1) *dst = *src;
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

#ifdef VV_BIG_WORD
static inline uint64_t vv_order_load(const uint8_t *p) {
    uint64_t word;
    (memcpy)(&word, p, sizeof word);
    return word;
}

static inline int vv_order_unequal(uint64_t x, uint64_t y) {
    return VV_BIG_WORD(64, x) < VV_BIG_WORD(64, y) ? -1 : 1;
}

#ifdef VV_APPLE_CLANG_SME2
static inline int vv_order_word(const uint8_t *a, const uint8_t *b) {
    uint64_t x = vv_order_load(a), y = vv_order_load(b);
    return x == y ? 0 : vv_order_unequal(x, y);
}
#endif
#endif

static inline int vv_byte_order(const uint8_t *a, const uint8_t *b, size_t n) {
#ifdef VV_BIG_WORD
    const size_t w = sizeof(uint64_t);
    if (n >= w) {
        uint64_t x = vv_order_load(a), y = vv_order_load(b);
        if (x != y) return vv_order_unequal(x, y);
        a += w;
        b += w;
        n -= w;
#ifdef VV_APPLE_CLANG_SME2
        if (n >= 128) return (memcmp)(a, b, n);
        while (n > 2*w) {
            int first = vv_order_word(a, b);
            if (first) return first;
            int second = vv_order_word(a + w, b + w);
            if (second) return second;
            a += 2*w;
            b += 2*w;
            n -= 2*w;
        }
        if (n > w) {
            int first = vv_order_word(a, b);
            if (first) return first;
        }
        /* The last word ends exactly at the boundary. Any overlap with
           earlier words consists entirely of bytes already known equal. */
        return vv_order_word(a + n - w, b + n - w);
#endif
    }
#ifdef VV_APPLE_CLANG_SME2
    while (n) {
        if (*a != *b) return (int)*a - (int)*b;
        ++a;
        ++b;
        --n;
    }
    return 0;
#endif
#endif
    return (memcmp)(a, b, n);
}

/* The first unequal byte or the fitted end. Never load across the view.
   Check the first pair before issuing a full word on early-exit workloads. */
static inline size_t vv_equal_prefix(const uint8_t *a, const uint8_t *b, size_t n) {
    if (!n || a[0] != b[0]) return 0;
    size_t i = 0;
    while (n-i >= sizeof(uint64_t)) {
        uint64_t x, y;
        (memcpy)(&x, a+i, sizeof x);
        (memcpy)(&y, b+i, sizeof y);
        if (x != y) break;
        i += sizeof x;
    }
    while (i < n && a[i] == b[i]) ++i;
    return i;
}

static inline size_t vv_ascii_prefix(const uint8_t *a, size_t n) {
    size_t i = 0;
    while (n-i >= sizeof(uint64_t)) {
        uint64_t x;
        (memcpy)(&x, a+i, sizeof x);
        if (x & UINT64_C(0x8080808080808080)) break;
        i += sizeof x;
    }
    while (i < n && a[i] < 128) ++i;
    return i;
}

/* Return the view length when no octet matches. The backward search uses
   bounded memchr blocks, then selects the last hit in the matching block. */
static inline size_t vv_octet_find(const vv_slice *view, uint8_t needle, bool reverse) {
    const uint8_t *data = view->data;
    size_t remaining = view->len;
    while (remaining) {
        size_t maximum = reverse ? 2048 : (size_t)PTRDIFF_MAX;
        size_t width = remaining < maximum ? remaining : maximum;
        size_t start = reverse ? remaining - width : view->len - remaining;
        if (reverse && data[start + width - 1] == needle) return start + width - 1;
        const uint8_t *hit = memchr(data + start, needle, width);
        if (hit) {
            if (!reverse) return start + (size_t)(hit - (data + start));
            size_t at = start + width;
            do { --at; } while (data[at] != needle);
            return at;
        }
        remaining -= width;
    }
    return view->len;
}

/* Both views contain initialized uint64_t elements and may overlap. */
static inline bool vv_word_slices_equal(const vv_slice *left, const vv_slice *right) {
    return left->len == right->len &&
        (!left->len || memcmp(left->data, right->data, left->len * sizeof(uint64_t)) == 0);
}

typedef struct vv_buffer {
    void *data;
    size_t len, cap;
} vv_buffer;

/* New owners have zeroed words. A successful empty owner needs no storage. */
static inline bool vv_owner_allocate(vv_owner *out, uint64_t words, bool overwritten) {
    if (words > SIZE_MAX / sizeof(uint64_t)) return false;
    uint64_t *data = words ? (uint64_t *)vv_allocation_result(
        overwritten ? VV_OVERWRITE_ALLOC((size_t)words, sizeof(*data))
                    : VV_CALLOC((size_t)words, sizeof(*data))) : NULL;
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
    *out = (vv_owner){.data = data, .len = count};
    return true;
}

static inline void vv_owner_drop(vv_owner *owner) {
#ifdef VV_OBSERVE_OWNERS
    if (owner->issued) vive_record_receipt(owner->bank, owner->epoch);
#endif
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

/* Reverse complete blocks from opposite ends. The caller exchanges the
   remaining elements with its normal typed operation. */
static inline size_t vv_reverse_blocks(void *start, size_t count, size_t stride) {
#if VV_HAS_BUILTIN(__builtin_shufflevector) && (defined(__x86_64__) || defined(__aarch64__)) && !defined(__CHERI_PURE_CAPABILITY__)
    if (stride != 8 && stride != 16) return 0;
    typedef uint64_t block __attribute__((vector_size(64)));
    unsigned char *bytes = start;
    const size_t width = sizeof(block) / stride;
    size_t k = 0;
    for (; count / 2 - k >= width; k += width) {
        unsigned char *front = bytes + k * stride;
        unsigned char *back = bytes + (count - k - width) * stride;
        block a, b;
        memcpy(&a, front, sizeof(a));
        memcpy(&b, back, sizeof(b));
        if (stride == 8) {
            a = __builtin_shufflevector(a,a,7,6,5,4,3,2,1,0);
            b = __builtin_shufflevector(b,b,7,6,5,4,3,2,1,0);
        } else {
            a = __builtin_shufflevector(a,a,6,7,4,5,2,3,0,1);
            b = __builtin_shufflevector(b,b,6,7,4,5,2,3,0,1);
        }
        memcpy(front, &b, sizeof(b));
        memcpy(back, &a, sizeof(a));
    }
    return k;
#else
    (void)start;
    (void)count;
    (void)stride;
    return 0;
#endif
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

typedef struct vv_slots {
    void *data;
    unsigned char *used;
    size_t len, cap;
} vv_slots;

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
static inline bool vv_slots_init_runs(vv_slots *out, uint64_t count, size_t stride) {
    vv_slots s = {0};
    if (!vv_slots_reserve_runs(&s,count,stride)) return false;
    *out=s;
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
    if (runs ? !vv_occupancy_range(s->used, s->cap, first, stop, true) :
               memchr(s->used + first, 0, stop - first) != NULL) return false;
    if (first == dest) return true;
    size_t distance = first < dest ? dest - first : first - dest;
    size_t exposed = distance < count ? distance : count;
    size_t incoming = dest < first ? dest : dest + count - exposed;
    size_t outgoing = dest < first ? stop - exposed : first;
    if (runs ? !vv_occupancy_range(s->used, s->cap, incoming, incoming+exposed, false) :
               memchr(s->used + incoming, 1, exposed) != NULL) return false;
    unsigned char *data = s->data;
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

#endif
