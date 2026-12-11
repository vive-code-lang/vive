/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_VIEWS_H
#define VIVE_VIEWS_H

#include "vive_words.h"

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
/* An in-bounds offset fits size_t. Keep the conversion in a function so
   even an unreachable access with a huge word literal compiles in C. */
static inline size_t vv_word_index(uint64_t offset) {
    return (size_t)offset;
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

#endif
