/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_BUFFERS_H
#define VIVE_BUFFERS_H

#include "vive_views.h"
#include <stdlib.h>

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
#endif /* !__cplusplus */

#endif
