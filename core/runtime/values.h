#ifndef VIVE_VALUES_H
#define VIVE_VALUES_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

/* Untimed tests can supply allocators with the same signatures as libc. */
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

typedef struct vv_buffer {
    void *data;
    size_t len, cap;
} vv_buffer;

/* New owners have zeroed words. A successful empty owner needs no storage. */
static inline bool vv_owner_new(vv_owner *out, uint64_t words) {
    if (words > SIZE_MAX / sizeof(uint64_t)) return false;
    uint64_t *data = words ? (uint64_t *)VV_CALLOC((size_t)words, sizeof(*data)) : NULL;
    if (words && !data) return false;
    out->data = data;
    out->len = (size_t)words;
    return true;
}

static inline void vv_owner_drop(vv_owner *owner) {
    VV_FREE(owner->data);
    owner->data = NULL;
    owner->len = 0;
}

/* The checked element operations maintain len; reserve changes only capacity.
   Bytes beyond len are uninitialized and must never be read or dropped. */
static inline bool vv_buffer_reserve(vv_buffer *buf, uint64_t count, size_t elem_size) {
    if (count <= buf->cap) return true;
    if (count > SIZE_MAX / elem_size) return false;
    void *data = VV_REALLOC(buf->data, (size_t)count * elem_size);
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

/* The caller has already dropped the initialized prefix. */
static inline void vv_buffer_free(vv_buffer *buf) {
    VV_FREE(buf->data);
    buf->data = NULL;
    buf->len = buf->cap = 0;
}

#endif
