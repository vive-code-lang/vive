#ifndef VIVE_HOST_OWNED_STORAGE_H
#define VIVE_HOST_OWNED_STORAGE_H

#include "vive_core.h"

/* Rust uses the same Layout tuple to allocate and release each backing block.
   Allocation can refuse; callbacks never unwind through native frames. */
extern void *vive_host_allocate(size_t bytes, size_t alignment);
extern void vive_host_deallocate(void *data, size_t bytes, size_t alignment);

/* Both the Rust provider and explicit Vive alignments use allocation with
   relocation. The resize algorithms retain every live value on refusal. */
typedef struct {
    void *(*allocate)(size_t bytes, size_t alignment);
    void (*deallocate)(void *data, size_t bytes, size_t alignment);
} vv_storage_allocator;

/* Preserve the ordinary allocator hooks, including their refusal policy.
   Only allocations wider than max_align_t need the saved base pointer. */
static inline void *vv_rt_object_allocate(size_t bytes, size_t alignment) {
    if (alignment <= _Alignof(max_align_t))
        return vv_allocation_result(VV_REALLOC(NULL, bytes));
    size_t extra = sizeof(void *) + alignment - 1;
    if (bytes > SIZE_MAX - extra) return NULL;
    void *base = vv_allocation_result(VV_REALLOC(NULL, bytes + extra));
    if (!base) return NULL;
    unsigned char *data = (unsigned char *)base + sizeof(void *);
    data += (-(uintptr_t)data) & (alignment - 1);
    memcpy(data - sizeof base, &base, sizeof base);
    return data;
}

static inline void vv_rt_object_deallocate(void *data, size_t bytes, size_t alignment) {
    (void)bytes;
    void *base = data;
    if (alignment > _Alignof(max_align_t))
        memcpy(&base, (unsigned char *)data - sizeof base, sizeof base);
    VV_FREE(base);
}

static inline bool vv_host_buffer_reserve(vv_buffer *buf, uint64_t count,
                                          size_t stride, size_t alignment, vv_storage_allocator allocator) {
    if (count <= buf->cap) return true;
    if (count > SIZE_MAX / stride) return false;
    size_t bytes = (size_t)count * stride;
    void *data = allocator.allocate(bytes, alignment);
    if (!data) return false;
    if (buf->cap) {
        memcpy(data, buf->data, buf->cap * stride);
        allocator.deallocate(buf->data, buf->cap * stride, alignment);
    }
    buf->data = data;
    buf->cap = (size_t)count;
    return true;
}

static inline bool vv_host_buffer_init(vv_buffer *out, uint64_t count,
                                       size_t stride, size_t alignment, vv_storage_allocator allocator) {
    vv_buffer value = {NULL, 0, 0};
    if (!vv_host_buffer_reserve(&value, count, stride, alignment, allocator)) return false;
    *out = value;
    return true;
}

static inline void vv_host_buffer_free(vv_buffer *buf, size_t stride, size_t alignment, vv_storage_allocator allocator) {
    if (buf->data) allocator.deallocate(buf->data, buf->cap * stride, alignment);
    buf->data = NULL;
    buf->len = buf->cap = 0;
}

static inline bool vv_host_buffer_shrink_to(vv_buffer *buf, uint64_t floor,
                                            size_t stride, size_t alignment, vv_storage_allocator allocator) {
    size_t target = vv_buffer_shrink_target(buf, floor);
    if (target == buf->cap) return true;
    if (!target) {
        vv_host_buffer_free(buf, stride, alignment, allocator);
        return true;
    }
    void *data = allocator.allocate(target * stride, alignment);
    if (!data) return false;
    memcpy(data, buf->data, buf->len * stride);
    allocator.deallocate(buf->data, buf->cap * stride, alignment);
    buf->data = data;
    buf->cap = target;
    return true;
}

static inline bool vv_host_slots_reserve(vv_slots *slots, uint64_t count,
                                         size_t stride, size_t alignment, vv_storage_allocator allocator) {
    if (count <= slots->cap) return true;
    if (stride == SIZE_MAX || count > SIZE_MAX / (stride + 1)) return false;
    size_t capacity = (size_t)count;
    unsigned char *data = allocator.allocate(capacity * (stride + 1), alignment);
    if (!data) return false;
    unsigned char *used = data + capacity * stride;
    if (slots->cap) {
        memcpy(data, slots->data, slots->cap * stride);
        memcpy(used, slots->used, slots->cap);
        allocator.deallocate(slots->data, slots->cap * (stride + 1), alignment);
    }
    memset(used + slots->cap, 0, capacity - slots->cap);
    slots->data = data;
    slots->used = used;
    slots->cap = capacity;
    return true;
}

static inline bool vv_host_slots_init(vv_slots *out, uint64_t count,
                                      size_t stride, size_t alignment, vv_storage_allocator allocator) {
    vv_slots value = {NULL, NULL, 0, 0};
    if (count && !vv_host_slots_reserve(&value, count, stride, alignment, allocator)) return false;
    *out = value;
    return true;
}

static inline void vv_host_slots_free(vv_slots *slots, size_t stride, size_t alignment, vv_storage_allocator allocator) {
    if (slots->data) allocator.deallocate(slots->data, slots->cap * (stride + 1), alignment);
    slots->data = NULL;
    slots->used = NULL;
    slots->len = slots->cap = 0;
}

#endif
