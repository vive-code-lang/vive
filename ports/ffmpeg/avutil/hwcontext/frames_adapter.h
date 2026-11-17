/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HWCONTEXT_FRAMES_ADAPTER_H
#define VIVE_HWCONTEXT_FRAMES_ADAPTER_H
#include "frames_api.h"

#define HF_PTR(t, v) ((t *)(uintptr_t)(v))
#define HF_ADDR(p) ((uint64_t)(uintptr_t)(p))
#define HF_CTX(v) HF_PTR(FFHWFramesContext, v)
#define HF_FRAME(v) HF_PTR(AVFrame, v)
#define HF_REF(v) HF_PTR(AVBufferRef, v)

static const AVClass hwframe_ctx_class = {
    .class_name = "AVHWFramesContext",
    .item_name = av_default_item_name,
    .version = LIBAVUTIL_VERSION_INT,
};

static void hwframe_ctx_free(void *opaque, uint8_t *data)
{
    av_assert0(vive_hframes_release(HF_ADDR(data)));
}

bool ff_vive_hf_zero(uint64_t n, uint64_t *p)
{
    *p = HF_ADDR(av_mallocz(n));
    return true;
}
bool ff_vive_hf_free_bytes(uint64_t p)
{
    av_free(HF_PTR(void, p));
    return true;
}
bool ff_vive_hf_retain(uint64_t ref, uint64_t *p)
{
    *p = HF_ADDR(av_buffer_ref(HF_REF(ref)));
    return true;
}
bool ff_vive_hf_unref(uint64_t p)
{
    AVBufferRef *ref = HF_REF(p);
    av_buffer_unref(&ref);
    return true;
}
bool ff_vive_hf_wrap(uint64_t p, uint64_t *ref)
{
    AVHWFramesContext *ctx = &HF_CTX(p)->p;
    *ref = HF_ADDR(av_buffer_create((uint8_t *)ctx, sizeof(*ctx), hwframe_ctx_free, NULL,
                                    AV_BUFFER_FLAG_READONLY));
    return true;
}
bool ff_vive_hf_publish(uint64_t p, uint64_t priv, uint64_t held)
{
    FFHWFramesContext *f = HF_CTX(p);
    FFHWDeviceContext *d = (FFHWDeviceContext *)HF_REF(held)->data;
    f->p.av_class = &hwframe_ctx_class;
    f->p.hwctx = HF_PTR(void, priv);
    f->p.device_ref = HF_REF(held);
    f->p.device_ctx = &d->p;
    f->p.format = f->p.sw_format = AV_PIX_FMT_NONE;
    f->hw_type = d->hw_type;
    return true;
}
bool ff_vive_hf_pools(uint64_t p, uint64_t *source, uint64_t *internal, uint64_t *pool)
{
    FFHWFramesContext *f = HF_CTX(p);
    *source = HF_ADDR(f->source_frames);
    *internal = HF_ADDR(f->pool_internal);
    *pool = HF_ADDR(f->p.pool);
    return true;
}
bool ff_vive_hf_hooks(uint64_t p, uint64_t *setup, uint64_t *teardown, uint64_t *user, uint64_t *getter)
{
    FFHWFramesContext *f = HF_CTX(p);
    *setup = f->hw_type->frames_init != NULL;
    *teardown = f->hw_type->frames_uninit != NULL;
    *user = f->p.free != NULL;
    *getter = f->hw_type->frames_get_buffer != NULL;
    return true;
}
bool ff_vive_hf_close_pool(uint64_t p)
{
    av_buffer_pool_uninit(&HF_CTX(p)->pool_internal);
    return true;
}
bool ff_vive_hf_uninit_driver(uint64_t p)
{
    HF_CTX(p)->hw_type->frames_uninit(&HF_CTX(p)->p);
    return true;
}
bool ff_vive_hf_free_user(uint64_t p)
{
    HF_CTX(p)->p.free(&HF_CTX(p)->p);
    return true;
}
bool ff_vive_hf_drop_source(uint64_t p)
{
    av_buffer_unref(&HF_CTX(p)->source_frames);
    return true;
}
bool ff_vive_hf_drop_device(uint64_t p)
{
    av_buffer_unref(&HF_CTX(p)->p.device_ref);
    return true;
}
bool ff_vive_hf_drop_private(uint64_t p)
{
    av_freep(&HF_CTX(p)->p.hwctx);
    return true;
}
bool ff_vive_hf_format_at(uint64_t p, uint64_t i, uint64_t *value)
{
    *value = (int64_t)HF_CTX(p)->hw_type->pix_fmts[i];
    return true;
}
bool ff_vive_hf_unsupported(uint64_t p)
{
    FFHWFramesContext *f = HF_CTX(p);
    av_log(&f->p, AV_LOG_ERROR, "The hardware pixel format '%s' is not supported by the device type '%s'\n",
           av_get_pix_fmt_name(f->p.format), f->hw_type->name);
    return true;
}
bool ff_vive_hf_dimensions(uint64_t p, uint64_t *rc)
{
    AVHWFramesContext *ctx = &HF_CTX(p)->p;
    *rc = (int64_t)av_image_check_size(ctx->width, ctx->height, 0, ctx);
    return true;
}
bool ff_vive_hf_init_driver(uint64_t p, uint64_t *rc)
{
    *rc = (int64_t)HF_CTX(p)->hw_type->frames_init(&HF_CTX(p)->p);
    return true;
}
bool ff_vive_hf_publish_pool(uint64_t p, uint64_t pool)
{
    HF_CTX(p)->p.pool = HF_PTR(AVBufferPool, pool);
    return true;
}
bool ff_vive_hf_pool_count(uint64_t p, uint64_t *count)
{
    *count = (int64_t)HF_CTX(p)->p.initial_pool_size;
    return true;
}
bool ff_vive_hf_slots(uint64_t count, uint64_t *p)
{
    *p = HF_ADDR(av_calloc(count, sizeof(AVFrame *)));
    return true;
}
bool ff_vive_hf_new_frame(uint64_t *p)
{
    *p = HF_ADDR(av_frame_alloc());
    return true;
}
bool ff_vive_hf_hold(uint64_t frames, uint64_t i, uint64_t p)
{
    HF_PTR(AVFrame *, frames)[i] = HF_FRAME(p);
    return true;
}
bool ff_vive_hf_free_slot(uint64_t frames, uint64_t i)
{
    av_frame_free(&HF_PTR(AVFrame *, frames)[i]);
    return true;
}
bool ff_vive_hf_free_frame(uint64_t p)
{
    AVFrame *f = HF_FRAME(p);
    av_frame_free(&f);
    return true;
}
bool ff_vive_hf_get_source(uint64_t ref, uint64_t p, uint64_t *rc)
{
    *rc = (int64_t)av_hwframe_get_buffer(HF_REF(ref), HF_FRAME(p), 0);
    return true;
}
bool ff_vive_hf_set_format(uint64_t ctx, uint64_t p)
{
    HF_FRAME(p)->format = HF_CTX(ctx)->p.format;
    return true;
}
bool ff_vive_hf_bind_frame(uint64_t ref, uint64_t p, uint64_t *held)
{
    HF_FRAME(p)->hw_frames_ctx = av_buffer_ref(HF_REF(ref));
    *held = HF_ADDR(HF_FRAME(p)->hw_frames_ctx);
    return true;
}
bool ff_vive_hf_get_driver(uint64_t ctx, uint64_t p, uint64_t *rc)
{
    *rc = (int64_t)HF_CTX(ctx)->hw_type->frames_get_buffer(&HF_CTX(ctx)->p, HF_FRAME(p));
    return true;
}
bool ff_vive_hf_unbind_frame(uint64_t p)
{
    av_buffer_unref(&HF_FRAME(p)->hw_frames_ctx);
    return true;
}
bool ff_vive_hf_extend_frame(uint64_t p)
{
    HF_FRAME(p)->extended_data = HF_FRAME(p)->data;
    return true;
}
bool ff_vive_hf_map_source(uint64_t ctx, uint64_t p, uint64_t src, uint64_t *rc)
{
    *rc = (int64_t)av_hwframe_map(HF_FRAME(p), HF_FRAME(src), HF_CTX(ctx)->source_allocation_map_flags);
    return true;
}
bool ff_vive_hf_map_failed(uint64_t ctx, uint64_t rc)
{
    av_log(&HF_CTX(ctx)->p, AV_LOG_ERROR, "Failed to map frame into derived frame context: %d.\n", (int)rc);
    return true;
}

AVBufferRef *av_hwframe_ctx_alloc(AVBufferRef *device_ref)
{
    FFHWDeviceContext *d = (FFHWDeviceContext *)device_ref->data;
    uint64_t p;
    av_assert0(vive_hframes_alloc(HF_ADDR(device_ref), sizeof(FFHWFramesContext), d->hw_type->frames_hwctx_size, &p));
    return HF_REF(p);
}
int av_hwframe_ctx_init(AVBufferRef *ref)
{
    FFHWFramesContext *f = (FFHWFramesContext *)ref->data;
    uint64_t rc;
    av_assert0(vive_hframes_init(HF_ADDR(ref), HF_ADDR(f), (int64_t)f->p.format, (int64_t)AV_PIX_FMT_NONE,
                                 AVERROR(ENOSYS), AVERROR(ENOMEM), &rc));
    return (int)rc;
}
int av_hwframe_get_buffer(AVBufferRef *ref, AVFrame *frame, int flags)
{
    uint64_t rc;
    av_assert0(vive_hframes_get(HF_ADDR(ref), HF_ADDR(ref->data), HF_ADDR(frame),
                                AVERROR(ENOSYS), AVERROR(EINVAL), AVERROR(ENOMEM), &rc));
    return (int)rc;
}
#undef HF_PTR
#undef HF_ADDR
#undef HF_CTX
#undef HF_FRAME
#undef HF_REF
#endif
