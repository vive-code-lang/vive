/*
 * This file is part of FFmpeg.
 *
 * FFmpeg is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public
 * License as published by the Free Software Foundation; either
 * version 2.1 of the License, or (at your option) any later version.
 *
 * FFmpeg is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU
 * Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with FFmpeg; if not, write to the Free Software
 * Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA
 */
// Portable host for the archived AVBuffer receiver. The public reference and
// private header retain the pinned FFmpeg layout. The registered study uses
// libavutil's own allocator, callbacks and checked byte-copy exports.
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
typedef struct AVBuffer AVBuffer;
#define BUFFER_FLAG_REALLOCATABLE 1
struct AVBuffer {
    uint8_t *data; /**< data described by this buffer */
    size_t size; /**< size of data in bytes */

    /**
     *  number of existing AVBufferRef instances referring to this buffer
     */
    atomic_uint refcount;

    /**
     * a callback for freeing the data
     */
    void (*free)(void *opaque, uint8_t *data);

    /**
     * an opaque pointer, to be used by the freeing callback
     */
    void *opaque;

    /**
     * A combination of AV_BUFFER_FLAG_*
     */
    int flags;

    /**
     * A combination of BUFFER_FLAG_*
     */
    int flags_internal;
};
typedef struct AVBufferRef {
    AVBuffer *buffer;

    /**
     * The data buffer. It is considered writable if and only if
     * this is the only reference to the buffer, in which case
     * av_buffer_is_writable() returns 1.
     */
    uint8_t *data;
    /**
     * Size of data in bytes.
     */
    size_t   size;
} AVBufferRef;
static void *av_malloc(size_t n) { return n > PTRDIFF_MAX ? NULL : malloc(n ? n : 1); }
static void *av_mallocz(size_t n) { return n > PTRDIFF_MAX ? NULL : calloc(1, n ? n : 1); }
static void *av_realloc(void *p, size_t n) { return n > PTRDIFF_MAX ? NULL : realloc(p, n ? n : 1); }
static void av_free(void *p) { free(p); }
static void av_freep(void *location) {
    void *old;
    memcpy(&old,location,sizeof old);
    memset(location,0,sizeof old);
    free(old);
}
static void av_buffer_default_free(void *unused, uint8_t *data) { (void)unused; free(data); }
static bool vive_buffer_copy(const uint8_t *src,size_t n,uint8_t *dst,size_t m,uint64_t count,uint64_t *out) {
    if (count>n || count>m) return false;
    memcpy(dst,src,count); *out=count; return true;
}
static bool vive_buffer_zero(uint8_t *dst,size_t n,uint64_t *out) { memset(dst,0,n); *out=n; return true; }

typedef void (*BufferFree)(void *, uint8_t *);

bool vive_buf_mem_new(uint64_t kind, uint64_t size, uint64_t *out)
{
    void *ptr;
    switch (kind) {
    case 0: ptr = av_malloc(size); break;
    case 1: ptr = av_realloc(NULL, size); break;
    case 2: ptr = av_mallocz(sizeof(AVBuffer)); break;
    default: ptr = av_mallocz(sizeof(AVBufferRef)); break;
    }
    *out = (uintptr_t)ptr;
    return ptr != NULL;
}
bool vive_buf_mem_free(uint64_t raw)
{
    av_free((void *)(uintptr_t)raw);
    return true;
}

bool vive_buf_header_init(uint64_t hdr, uint64_t data, uint64_t size, uint64_t cb, uint64_t opaque, uint64_t flags)
{
    AVBuffer *b = (AVBuffer *)(uintptr_t)hdr;
    b->data = (uint8_t *)(uintptr_t)data;
    b->size = size;
    b->free = cb ? (BufferFree)(uintptr_t)cb : av_buffer_default_free;
    b->opaque = (void *)(uintptr_t)opaque;
    atomic_init(&b->refcount, 1);
    b->flags = (int)flags;
    return true;
}
bool vive_buf_ref_init(uint64_t ref, uint64_t hdr, uint64_t data, uint64_t size)
{
    AVBufferRef *r = (AVBufferRef *)(uintptr_t)ref;
    *r = (AVBufferRef){ .buffer = (AVBuffer *)(uintptr_t)hdr, .data = (uint8_t *)(uintptr_t)data, .size = size };
    return true;
}
bool vive_buf_ref_clone(uint64_t dst, uint64_t src, uint64_t *hdr)
{
    AVBufferRef *to = (AVBufferRef *)(uintptr_t)dst;
    *to = *(const AVBufferRef *)(uintptr_t)src;
    *hdr = (uintptr_t)to->buffer;
    return true;
}
bool vive_buf_ref_view(uint64_t ref, uint64_t *hdr, uint64_t *data, uint64_t *size)
{
    const AVBufferRef *r = (const AVBufferRef *)(uintptr_t)ref;
    *hdr = (uintptr_t)r->buffer;
    *data = (uintptr_t)r->data;
    *size = r->size;
    return true;
}
bool vive_buf_header_view(uint64_t hdr, uint64_t *data, uint64_t *flags, uint64_t *internal)
{
    const AVBuffer *b = (const AVBuffer *)(uintptr_t)hdr;
    *data = (uintptr_t)b->data;
    *flags = (unsigned)b->flags;
    *internal = (unsigned)b->flags_internal;
    return true;
}
bool vive_buf_ref_count(uint64_t hdr, uint64_t *count)
{
    *count = atomic_load(&((AVBuffer *)(uintptr_t)hdr)->refcount);
    return true;
}
bool vive_buf_acquire(uint64_t hdr)
{
    atomic_fetch_add_explicit(&((AVBuffer *)(uintptr_t)hdr)->refcount, 1, memory_order_relaxed);
    return true;
}
bool vive_buf_release(uint64_t hdr, uint64_t *before)
{
    *before = atomic_fetch_sub_explicit(&((AVBuffer *)(uintptr_t)hdr)->refcount, 1, memory_order_acq_rel);
    return true;
}
bool vive_buf_invoke_free(uint64_t hdr)
{
    AVBuffer *b = (AVBuffer *)(uintptr_t)hdr;
    b->free(b->opaque, b->data);
    return true;
}

bool vive_buf_exchange(uint64_t slot, uint64_t incoming, uint64_t *hdr)
{
    AVBufferRef **dst = (AVBufferRef **)(uintptr_t)slot;
    AVBufferRef *src = (AVBufferRef *)(uintptr_t)incoming;
    *hdr = (uintptr_t)(dst ? (*dst)->buffer : src->buffer);
    if (dst && src)
        **dst = *src;
    if (src)
        av_freep(&src);
    else
        av_freep(dst);
    return true;
}
bool vive_buf_slot_load(uint64_t slot, uint64_t *ref)
{
    *ref = (uintptr_t)*(AVBufferRef **)(uintptr_t)slot;
    return true;
}
bool vive_buf_slot_store(uint64_t slot, uint64_t ref)
{
    *(AVBufferRef **)(uintptr_t)slot = (AVBufferRef *)(uintptr_t)ref;
    return true;
}
bool vive_buf_permit_realloc(uint64_t ref)
{
    ((AVBufferRef *)(uintptr_t)ref)->buffer->flags_internal |= BUFFER_FLAG_REALLOCATABLE;
    return true;
}
bool vive_buf_resize_owned(uint64_t ref, uint64_t size)
{
    AVBufferRef *r = (AVBufferRef *)(uintptr_t)ref;
    uint8_t *p = av_realloc(r->buffer->data, size);
    if (!p)
        return false;
    r->buffer->data = r->data = p;
    r->buffer->size = r->size = size;
    return true;
}
bool vive_buf_copy_data(uint64_t dst, uint64_t src, uint64_t count)
{
    const AVBufferRef *from = (const AVBufferRef *)(uintptr_t)src;
    AVBufferRef *to = (AVBufferRef *)(uintptr_t)dst;
    uint64_t written;
    return vive_buffer_copy(from->data, from->size, to->data, to->size, count, &written);
}
bool vive_buf_zero_data(uint64_t data, uint64_t size)
{
    uint64_t written;
    return vive_buffer_zero((uint8_t *)(uintptr_t)data, size, &written);
}
bool vive_buf_match_view(uint64_t dst, uint64_t src)
{
    AVBufferRef *d = (AVBufferRef *)(uintptr_t)dst;
    const AVBufferRef *s = (const AVBufferRef *)(uintptr_t)src;
    d->data = s->data;
    d->size = s->size;
    return true;
}

