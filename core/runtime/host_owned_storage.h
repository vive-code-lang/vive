#ifndef VIVE_HOST_OWNED_STORAGE_H
#define VIVE_HOST_OWNED_STORAGE_H

#include "vive_core.h"

/* Rust uses the same Layout tuple to allocate and release each backing block.
   Allocation can refuse; callbacks never unwind through native frames. */
extern void *vive_host_allocate(size_t bytes, size_t alignment);
extern void vive_host_deallocate(void *data, size_t bytes, size_t alignment);

static inline bool vv_host_buffer_reserve(vv_buffer *buf, uint64_t count,
                                          size_t stride, size_t alignment) {
    if (count <= buf->cap) return true;
    if (count > SIZE_MAX / stride) return false;
    size_t bytes = (size_t)count * stride;
    void *data = vive_host_allocate(bytes, alignment);
    if (!data) return false;
    if (buf->cap) {
        memcpy(data, buf->data, buf->cap * stride);
        vive_host_deallocate(buf->data, buf->cap * stride, alignment);
    }
    buf->data = data;
    buf->cap = (size_t)count;
    return true;
}

static inline bool vv_host_buffer_init(vv_buffer *out, uint64_t count,
                                       size_t stride, size_t alignment) {
    vv_buffer value = {NULL, 0, 0};
    if (!vv_host_buffer_reserve(&value, count, stride, alignment)) return false;
    *out = value;
    return true;
}

static inline void vv_host_buffer_free(vv_buffer *buf, size_t stride, size_t alignment) {
    if (buf->cap) vive_host_deallocate(buf->data, buf->cap * stride, alignment);
    buf->data = NULL;
    buf->len = buf->cap = 0;
}

static inline bool vv_host_buffer_shrink_to(vv_buffer *buf, uint64_t floor,
                                            size_t stride, size_t alignment) {
    size_t target = vv_buffer_shrink_target(buf, floor);
    if (target == buf->cap) return true;
    if (!target) {
        vv_host_buffer_free(buf, stride, alignment);
        return true;
    }
    void *data = vive_host_allocate(target * stride, alignment);
    if (!data) return false;
    memcpy(data, buf->data, buf->len * stride);
    vive_host_deallocate(buf->data, buf->cap * stride, alignment);
    buf->data = data;
    buf->cap = target;
    return true;
}

static inline bool vv_host_slots_reserve(vv_slots *slots, uint64_t count,
                                         size_t stride, size_t alignment) {
    if (count <= slots->cap) return true;
    if (stride == SIZE_MAX || count > SIZE_MAX / (stride + 1)) return false;
    size_t capacity = (size_t)count;
    unsigned char *data = vive_host_allocate(capacity * (stride + 1), alignment);
    if (!data) return false;
    unsigned char *used = data + capacity * stride;
    if (slots->cap) {
        memcpy(data, slots->data, slots->cap * stride);
        memcpy(used, slots->used, slots->cap);
        vive_host_deallocate(slots->data, slots->cap * (stride + 1), alignment);
    }
    memset(used + slots->cap, 0, capacity - slots->cap);
    slots->data = data;
    slots->used = used;
    slots->cap = capacity;
    return true;
}

static inline bool vv_host_slots_init(vv_slots *out, uint64_t count,
                                      size_t stride, size_t alignment) {
    vv_slots value = {NULL, NULL, 0, 0};
    if (!vv_host_slots_reserve(&value, count, stride, alignment)) return false;
    *out = value;
    return true;
}

static inline void vv_host_slots_free(vv_slots *slots, size_t stride, size_t alignment) {
    if (slots->cap) vive_host_deallocate(slots->data, slots->cap * (stride + 1), alignment);
    slots->data = NULL;
    slots->used = NULL;
    slots->len = slots->cap = 0;
}

#endif
