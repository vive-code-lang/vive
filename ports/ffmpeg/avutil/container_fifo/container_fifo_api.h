/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_container_fifo.h>
#define CF_WORD(p) ((uint64_t)(uintptr_t)(p))
#define CF_STATUS(s) ((uint64_t)(int64_t)(s))
#define CF_CALL(f, ...) av_assert0(vive_cf_##f(__VA_ARGS__))
static inline AVContainerFifo *cf_queue(uint64_t raw) { return (AVContainerFifo *)(uintptr_t)raw; }
static inline void *cf_pointer(uint64_t raw) { return (void *)(uintptr_t)raw; }

static void cf_finalized(AVRefStructOpaque opaque, void *queue)
{
    uint64_t result;
    CF_CALL(destroy, CF_WORD(queue), &result);
}
static int cf_entry_init(AVRefStructOpaque opaque, void *entry)
{
    uint64_t status;
    CF_CALL(init_entry, CF_WORD(opaque.nc), CF_WORD(entry), &status);
    return (int)status;
}
static void cf_entry_reset(AVRefStructOpaque opaque, void *entry)
{
    AVContainerFifo *q = opaque.nc;
    q->container_reset(q->opaque, *(void **)entry);
}
static void cf_entry_free(AVRefStructOpaque opaque, void *entry)
{
    AVContainerFifo *q = opaque.nc;
    q->container_free(q->opaque, *(void **)entry);
}

bool ff_vive_cf_new(uint64_t config, uint64_t *out)
{
    AVContainerFifo *q = av_refstruct_alloc_ext(sizeof(*q), 0, NULL, cf_finalized);
    if (q) *q = *cf_queue(config);
    *out = CF_WORD(q); return true;
}
bool ff_vive_cf_retain(uint64_t raw, uint64_t *held)
{ *held = CF_WORD(av_refstruct_ref(cf_queue(raw))); return true; }
bool ff_vive_cf_release(uint64_t raw)
{ AVContainerFifo *q = cf_queue(raw); av_refstruct_unref(&q); return true; }
bool ff_vive_cf_take(uint64_t slot, uint64_t *out)
{ AVContainerFifo **q = (AVContainerFifo **)(uintptr_t)slot; *out = CF_WORD(*q); *q = NULL; return true; }
bool ff_vive_cf_new_ring(uint64_t raw, uint64_t capacity, uint64_t flags, uint64_t *out)
{
    AVContainerFifo *q = cf_queue(raw);
    q->fifo = av_fifo_alloc2(capacity, sizeof(void *), flags);
    *out = CF_WORD(q->fifo); return true;
}
bool ff_vive_cf_new_pool(uint64_t raw, uint64_t *out)
{
    AVContainerFifo *q = cf_queue(raw);
    q->pool = av_refstruct_pool_alloc_ext(sizeof(void *), 0, q, cf_entry_init, cf_entry_reset,
                                          cf_entry_free, NULL);
    *out = CF_WORD(q->pool); return true;
}
bool ff_vive_cf_has_ring(uint64_t q, uint64_t *has) { *has = !!cf_queue(q)->fifo; return true; }
bool ff_vive_cf_close_ring(uint64_t q) { av_fifo_freep2(&cf_queue(q)->fifo); return true; }
bool ff_vive_cf_close_pool(uint64_t q) { av_refstruct_pool_uninit(&cf_queue(q)->pool); return true; }
bool ff_vive_cf_ring_count(uint64_t q, uint64_t *count) { *count = av_fifo_can_read(cf_queue(q)->fifo); return true; }
bool ff_vive_cf_ring_read(uint64_t q, uint64_t *entry, uint64_t *status)
{
    void *p = NULL;
    *status = CF_STATUS(av_fifo_read(cf_queue(q)->fifo, &p, 1));
    *entry = CF_WORD(p); return true;
}
bool ff_vive_cf_ring_peek(uint64_t q, uint64_t offset, uint64_t *entry, uint64_t *status)
{
    void *p = NULL;
    *status = CF_STATUS(av_fifo_peek(cf_queue(q)->fifo, &p, 1, offset));
    *entry = CF_WORD(p); return true;
}
bool ff_vive_cf_ring_write(uint64_t q, uint64_t entry, uint64_t *status)
{ void *p = cf_pointer(entry); *status = CF_STATUS(av_fifo_write(cf_queue(q)->fifo, &p, 1)); return true; }
bool ff_vive_cf_pool_get(uint64_t q, uint64_t *entry)
{ *entry = CF_WORD(av_refstruct_pool_get(cf_queue(q)->pool)); return true; }
bool ff_vive_cf_drop_entry(uint64_t entry)
{ void *p = cf_pointer(entry); av_refstruct_unref(&p); return true; }
bool ff_vive_cf_object(uint64_t entry, uint64_t *out)
{ *out = CF_WORD(*(void **)(uintptr_t)entry); return true; }
bool ff_vive_cf_object_alloc(uint64_t raw, uint64_t *obj)
{ AVContainerFifo *q = cf_queue(raw); *obj = CF_WORD(q->container_alloc(q->opaque)); return true; }
bool ff_vive_cf_store_object(uint64_t entry, uint64_t obj)
{ *(void **)(uintptr_t)entry = cf_pointer(obj); return true; }
bool ff_vive_cf_transfer(uint64_t raw, uint64_t dst, uint64_t src, uint64_t flags, uint64_t *status)
{
    AVContainerFifo *q = cf_queue(raw);
    *status = CF_STATUS(q->fifo_transfer(q->opaque, cf_pointer(dst), cf_pointer(src), flags));
    return true;
}
bool ff_vive_cf_nomem(uint64_t *out) { *out = CF_STATUS(AVERROR(ENOMEM)); return true; }
bool ff_vive_cf_frame_ref(uint64_t dst, uint64_t src, uint64_t *status)
{ *status = CF_STATUS(av_frame_ref(cf_pointer(dst), cf_pointer(src))); return true; }
bool ff_vive_cf_frame_move(uint64_t dst, uint64_t src)
{ av_frame_move_ref(cf_pointer(dst), cf_pointer(src)); return true; }

AVContainerFifo *av_container_fifo_alloc(void *opaque, void *(*alloc)(void *),
                                         void (*reset)(void *, void *), void (*free_cb)(void *, void *),
                                         int (*transfer)(void *, void *, void *, unsigned), unsigned flags)
{
    AVContainerFifo config = {
        .opaque = opaque, .container_alloc = alloc, .container_reset = reset,
        .container_free = free_cb, .fifo_transfer = transfer,
    };
    uint64_t queue;
    CF_CALL(alloc, CF_WORD(&config), &queue);
    return cf_queue(queue);
}
void av_container_fifo_free(AVContainerFifo **holder)
{ uint64_t result; CF_CALL(free, CF_WORD(holder), &result); }
int av_container_fifo_write(AVContainerFifo *q, void *obj, unsigned flags)
{ uint64_t status; CF_CALL(access, CF_WORD(q), CF_WORD(obj), flags, 1, &status); return (int)status; }
int av_container_fifo_read(AVContainerFifo *q, void *obj, unsigned flags)
{ uint64_t status; CF_CALL(access, CF_WORD(q), CF_WORD(obj), flags, 0, &status); return (int)status; }
size_t av_container_fifo_can_read(const AVContainerFifo *q)
{ uint64_t n; CF_CALL(used, CF_WORD(q), &n); return n; }
int av_container_fifo_peek(AVContainerFifo *q, void **output, size_t offset)
{
    uint64_t obj, status;
    CF_CALL(peek, CF_WORD(q), offset, &obj, &status);
    if ((int)status >= 0) *output = cf_pointer(obj);
    return (int)status;
}
void av_container_fifo_drain(AVContainerFifo *q, size_t count)
{
    uint64_t n, result;
    CF_CALL(range, av_container_fifo_can_read(q), count, &n);
    CF_CALL(drain, CF_WORD(q), n, &result);
}
static void *cf_frame_alloc(void *opaque) { return av_frame_alloc(); }
static void cf_frame_reset(void *opaque, void *obj) { av_frame_unref(obj); }
static void cf_frame_free(void *opaque, void *obj) { AVFrame *f = obj; av_frame_free(&f); }
static int cf_frame_transfer(void *opaque, void *dst, void *src, unsigned flags)
{ uint64_t status; CF_CALL(frame_transfer, CF_WORD(dst), CF_WORD(src), flags, &status); return (int)status; }
AVContainerFifo *av_container_fifo_alloc_avframe(unsigned flags)
{ return av_container_fifo_alloc(NULL, cf_frame_alloc, cf_frame_reset, cf_frame_free, cf_frame_transfer, 0); }
