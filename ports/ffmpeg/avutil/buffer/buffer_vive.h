/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_buffer.h>

typedef void (*BufferFree)(void *, uint8_t *);

bool ff_vive_buf_mem_new(uint64_t kind, uint64_t size, uint64_t *out)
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
bool ff_vive_buf_mem_free(uint64_t raw)
{
    av_free((void *)(uintptr_t)raw);
    return true;
}

bool ff_vive_buf_header_init(uint64_t hdr, uint64_t data, uint64_t size, uint64_t cb, uint64_t opaque, uint64_t flags)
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
bool ff_vive_buf_ref_init(uint64_t ref, uint64_t hdr, uint64_t data, uint64_t size)
{
    AVBufferRef *r = (AVBufferRef *)(uintptr_t)ref;
    *r = (AVBufferRef){ .buffer = (AVBuffer *)(uintptr_t)hdr, .data = (uint8_t *)(uintptr_t)data, .size = size };
    return true;
}
bool ff_vive_buf_ref_clone(uint64_t dst, uint64_t src, uint64_t *hdr)
{
    AVBufferRef *to = (AVBufferRef *)(uintptr_t)dst;
    *to = *(const AVBufferRef *)(uintptr_t)src;
    *hdr = (uintptr_t)to->buffer;
    return true;
}
bool ff_vive_buf_ref_view(uint64_t ref, uint64_t *hdr, uint64_t *data, uint64_t *size)
{
    const AVBufferRef *r = (const AVBufferRef *)(uintptr_t)ref;
    *hdr = (uintptr_t)r->buffer;
    *data = (uintptr_t)r->data;
    *size = r->size;
    return true;
}
bool ff_vive_buf_header_view(uint64_t hdr, uint64_t *data, uint64_t *flags, uint64_t *internal)
{
    const AVBuffer *b = (const AVBuffer *)(uintptr_t)hdr;
    *data = (uintptr_t)b->data;
    *flags = (unsigned)b->flags;
    *internal = (unsigned)b->flags_internal;
    return true;
}
bool ff_vive_buf_ref_count(uint64_t hdr, uint64_t *count)
{
    *count = atomic_load(&((AVBuffer *)(uintptr_t)hdr)->refcount);
    return true;
}
bool ff_vive_buf_acquire(uint64_t hdr)
{
    atomic_fetch_add_explicit(&((AVBuffer *)(uintptr_t)hdr)->refcount, 1, memory_order_relaxed);
    return true;
}
bool ff_vive_buf_release(uint64_t hdr, uint64_t *before)
{
    *before = atomic_fetch_sub_explicit(&((AVBuffer *)(uintptr_t)hdr)->refcount, 1, memory_order_acq_rel);
    return true;
}
bool ff_vive_buf_invoke_free(uint64_t hdr)
{
    AVBuffer *b = (AVBuffer *)(uintptr_t)hdr;
    b->free(b->opaque, b->data);
    return true;
}

bool ff_vive_buf_exchange(uint64_t slot, uint64_t incoming, uint64_t *hdr)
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
bool ff_vive_buf_slot_load(uint64_t slot, uint64_t *ref)
{
    *ref = (uintptr_t)*(AVBufferRef **)(uintptr_t)slot;
    return true;
}
bool ff_vive_buf_slot_store(uint64_t slot, uint64_t ref)
{
    *(AVBufferRef **)(uintptr_t)slot = (AVBufferRef *)(uintptr_t)ref;
    return true;
}
bool ff_vive_buf_permit_realloc(uint64_t ref)
{
    ((AVBufferRef *)(uintptr_t)ref)->buffer->flags_internal |= BUFFER_FLAG_REALLOCATABLE;
    return true;
}
bool ff_vive_buf_resize_owned(uint64_t ref, uint64_t size)
{
    AVBufferRef *r = (AVBufferRef *)(uintptr_t)ref;
    uint8_t *p = av_realloc(r->buffer->data, size);
    if (!p)
        return false;
    r->buffer->data = r->data = p;
    r->buffer->size = r->size = size;
    return true;
}
bool ff_vive_buf_copy_data(uint64_t dst, uint64_t src, uint64_t count)
{
    const AVBufferRef *from = (const AVBufferRef *)(uintptr_t)src;
    AVBufferRef *to = (AVBufferRef *)(uintptr_t)dst;
    uint64_t written;
    return vive_buffer_copy(from->data, from->size, to->data, to->size, count, &written);
}
bool ff_vive_buf_zero_data(uint64_t data, uint64_t size)
{
    uint64_t written;
    return vive_buffer_zero((uint8_t *)(uintptr_t)data, size, &written);
}
bool ff_vive_buf_match_view(uint64_t dst, uint64_t src)
{
    AVBufferRef *d = (AVBufferRef *)(uintptr_t)dst;
    const AVBufferRef *s = (const AVBufferRef *)(uintptr_t)src;
    d->data = s->data;
    d->size = s->size;
    return true;
}

static AVBufferRef *buffer_create(AVBuffer *b, uint8_t *data, size_t size, BufferFree cb, void *opaque, int flags)
{
    uint64_t out;
    return vive_buffer_attach((uintptr_t)b, (uintptr_t)data, size, (uintptr_t)cb, (uintptr_t)opaque,
                              (unsigned)flags, &out) ? (AVBufferRef *)(uintptr_t)out : NULL;
}
AVBufferRef *av_buffer_create(uint8_t *data, size_t size, BufferFree cb, void *opaque, int flags)
{
    uint64_t out;
    return vive_buffer_create((uintptr_t)data, size, (uintptr_t)cb, (uintptr_t)opaque,
                              (unsigned)flags, &out) ? (AVBufferRef *)(uintptr_t)out : NULL;
}
void av_buffer_default_free(void *opaque, uint8_t *data) { av_free(data); }
AVBufferRef *av_buffer_alloc(size_t size)
{
    uint64_t ref;
    return vive_buffer_alloc(size, 0, &ref) ? (AVBufferRef *)(uintptr_t)ref : NULL;
}
AVBufferRef *av_buffer_allocz(size_t size)
{
    uint64_t ref;
    return vive_buffer_alloc(size, 1, &ref) ? (AVBufferRef *)(uintptr_t)ref : NULL;
}
AVBufferRef *av_buffer_ref(const AVBufferRef *buf)
{
    uint64_t ref;
    return vive_buffer_clone((uintptr_t)buf, &ref) ? (AVBufferRef *)(uintptr_t)ref : NULL;
}
void av_buffer_unref(AVBufferRef **buf)
{
    uint64_t out;
    if (buf && *buf)
        av_assert0(vive_buffer_unref((uintptr_t)buf, &out));
}
int av_buffer_is_writable(const AVBufferRef *buf)
{
    uint64_t res;
    av_assert0(vive_buffer_writable((uintptr_t)buf, &res));
    return (int)res;
}
void *av_buffer_get_opaque(const AVBufferRef *buf) { return buf->buffer->opaque; }
int av_buffer_get_ref_count(const AVBufferRef *buf) { return atomic_load(&buf->buffer->refcount); }
int av_buffer_make_writable(AVBufferRef **buf)
{
    uint64_t res;
    return vive_buffer_make_writable((uintptr_t)buf, &res) && !res ? 0 : AVERROR(ENOMEM);
}
int av_buffer_realloc(AVBufferRef **buf, size_t size)
{
    uint64_t res;
    return vive_buffer_resize((uintptr_t)buf, size, &res) && !res ? 0 : AVERROR(ENOMEM);
}
int av_buffer_replace(AVBufferRef **dst, const AVBufferRef *src)
{
    uint64_t res;
    return vive_buffer_replace((uintptr_t)dst, (uintptr_t)src, &res) && !res ? 0 : AVERROR(ENOMEM);
}
