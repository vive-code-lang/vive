/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mapping_api.h"

#define HWM_PTR(type, word) ((type *)(uintptr_t)(word))
#define HWM_WORD(ptr) ((uint64_t)(uintptr_t)(ptr))
#define HWM_INT(value) ((uint64_t)(int64_t)(value))

typedef int (*ff_hwm_query_fn)(AVHWFramesContext *, enum AVHWFrameTransferDirection, enum AVPixelFormat **);
typedef int (*ff_hwm_map_fn)(AVHWFramesContext *, AVFrame *, const AVFrame *, int);
typedef int (*ff_hwm_derive_fn)(AVHWFramesContext *, AVHWFramesContext *, int);
typedef void (*ff_hwm_unmap_fn)(AVHWFramesContext *, HWMapDescriptor *);

bool ff_hwm_frame_state(uint64_t v, uint64_t *ref, uint64_t *buffer, uint64_t *fmt)
{
    const AVFrame *f = HWM_PTR(AVFrame, v);
    *ref = HWM_WORD(f->hw_frames_ctx); *buffer = HWM_WORD(f->buf[0]); *fmt = HWM_INT(f->format);
    return true;
}
bool ff_hwm_data(uint64_t ref, uint64_t *out)
{
    *out = ref ? HWM_WORD(HWM_PTR(AVBufferRef, ref)->data) : 0;
    return true;
}
bool ff_hwm_origin(uint64_t ctx, uint64_t *ref)
{
    *ref = HWM_WORD(HWM_PTR(FFHWFramesContext, ctx)->source_frames); return true;
}
bool ff_hwm_context_formats(uint64_t ctx, uint64_t *hardware, uint64_t *software)
{
    const AVHWFramesContext *f = HWM_PTR(AVHWFramesContext, ctx);
    *hardware = HWM_INT(f->format); *software = HWM_INT(f->sw_format); return true;
}
bool ff_hwm_context_size(uint64_t ctx, uint64_t *width, uint64_t *height)
{
    const AVHWFramesContext *f = HWM_PTR(AVHWFramesContext, ctx);
    *width = HWM_INT(f->width); *height = HWM_INT(f->height); return true;
}
bool ff_hwm_frame_size(uint64_t frame, uint64_t *width, uint64_t *height)
{
    const AVFrame *f = HWM_PTR(AVFrame, frame);
    *width = HWM_INT(f->width); *height = HWM_INT(f->height); return true;
}
bool ff_hwm_set_size(uint64_t frame, uint64_t width, uint64_t height)
{
    AVFrame *f = HWM_PTR(AVFrame, frame);
    f->width = (int)width; f->height = (int)height; return true;
}
bool ff_hwm_set_format(uint64_t frame, uint64_t fmt)
{
    HWM_PTR(AVFrame, frame)->format = (int)fmt; return true;
}
bool ff_hwm_query_callback(uint64_t ctx, uint64_t *out)
{
    *out = HWM_WORD(HWM_PTR(FFHWFramesContext, ctx)->hw_type->transfer_get_formats); return true;
}
bool ff_hwm_call_query(uint64_t callback, uint64_t ctx, uint64_t dir, uint64_t slot, uint64_t *status)
{
    ff_hwm_query_fn query = (ff_hwm_query_fn)(uintptr_t)callback;
    *status = HWM_INT(query(HWM_PTR(AVHWFramesContext, ctx), (enum AVHWFrameTransferDirection)dir,
                            HWM_PTR(enum AVPixelFormat *, slot))); return true;
}
bool ff_hwm_first_format(uint64_t slot, uint64_t *out)
{
    *out = HWM_INT(**HWM_PTR(enum AVPixelFormat *, slot)); return true;
}
bool ff_hwm_release_formats(uint64_t slot)
{
    av_freep(HWM_PTR(enum AVPixelFormat *, slot)); return true;
}
bool ff_hwm_transfer_from(uint64_t ctx, uint64_t dst, uint64_t src, uint64_t *status)
{
    FFHWFramesContext *f = HWM_PTR(FFHWFramesContext, ctx);
    *status = HWM_INT(f->hw_type->transfer_data_from(&f->p, HWM_PTR(AVFrame, dst), HWM_PTR(const AVFrame, src)));
    return true;
}
bool ff_hwm_transfer_to(uint64_t ctx, uint64_t dst, uint64_t src, uint64_t *status)
{
    FFHWFramesContext *f = HWM_PTR(FFHWFramesContext, ctx);
    *status = HWM_INT(f->hw_type->transfer_data_to(&f->p, HWM_PTR(AVFrame, dst), HWM_PTR(const AVFrame, src)));
    return true;
}
bool ff_hwm_diagnostic(uint64_t ctx, uint64_t kind)
{
    AVHWFramesContext *frame_ctx = HWM_PTR(AVHWFramesContext, ctx);
    switch (kind) {
    case 0: av_log(frame_ctx, AV_LOG_ERROR, "A device with a derived frame context cannot be used as "
                   "the source of a HW -> HW transfer."); break;
    case 1: av_log(frame_ctx, AV_LOG_ERROR, "A device with a derived frame context cannot be used as "
                   "the destination of a HW -> HW transfer."); break;
    default: av_log(frame_ctx, AV_LOG_ERROR, "Invalid mapping found when attempting unmap.\n"); break;
    }
    return true;
}
bool ff_hwm_frame_new(uint64_t *out) { *out = HWM_WORD(av_frame_alloc()); return true; }
bool ff_hwm_frame_free(uint64_t frame)
{
    AVFrame *f = HWM_PTR(AVFrame, frame); av_frame_free(&f); return true;
}
bool ff_hwm_frame_buffer(uint64_t frame, uint64_t *status)
{
    *status = HWM_INT(av_frame_get_buffer(HWM_PTR(AVFrame, frame), 0)); return true;
}
bool ff_hwm_move_frame(uint64_t dst, uint64_t src)
{
    av_frame_move_ref(HWM_PTR(AVFrame, dst), HWM_PTR(AVFrame, src)); return true;
}

int av_hwframe_transfer_get_formats(AVBufferRef *ref, enum AVHWFrameTransferDirection dir,
                                    enum AVPixelFormat **formats, int flags)
{
    uint64_t result;
    av_assert0(vive_hwmap_formats(HWM_WORD(ref), (unsigned)dir, HWM_WORD(formats), AVERROR(ENOSYS), &result));
    return (int)result;
}
int av_hwframe_transfer_data(AVFrame *dst, const AVFrame *src, int flags)
{
    enum AVPixelFormat *formats;
    uint64_t result;
    av_assert0(vive_hwmap_transfer(HWM_WORD(dst), HWM_WORD(src), HWM_WORD(&formats),
                                  AV_HWFRAME_TRANSFER_DIRECTION_FROM, AVERROR(ENOSYS),
                                  AVERROR(ENOMEM), AVERROR(EINVAL), &result));
    return (int)result;
}

bool ff_hwm_descriptor_new(uint64_t *out)
{
    *out = HWM_WORD(av_mallocz(sizeof(HWMapDescriptor))); return true;
}
bool ff_hwm_set_source(uint64_t desc, uint64_t frame)
{
    HWM_PTR(HWMapDescriptor, desc)->source = HWM_PTR(AVFrame, frame); return true;
}
bool ff_hwm_frame_ref(uint64_t dst, uint64_t src, uint64_t *status)
{
    *status = HWM_INT(av_frame_ref(HWM_PTR(AVFrame, dst), HWM_PTR(AVFrame, src))); return true;
}
bool ff_hwm_retain(uint64_t ref, uint64_t *out)
{
    *out = HWM_WORD(av_buffer_ref(HWM_PTR(AVBufferRef, ref))); return true;
}
bool ff_hwm_set_owner(uint64_t desc, uint64_t ref)
{
    HWM_PTR(HWMapDescriptor, desc)->hw_frames_ctx = HWM_PTR(AVBufferRef, ref); return true;
}
bool ff_hwm_set_unmap(uint64_t desc, uint64_t callback, uint64_t opaque)
{
    HWMapDescriptor *d = HWM_PTR(HWMapDescriptor, desc);
    d->unmap = (ff_hwm_unmap_fn)(uintptr_t)callback; d->priv = HWM_PTR(void, opaque); return true;
}
static void ff_hwm_descriptor_release(void *ctx, uint8_t *data)
{
    av_assert0(vive_hwmap_release(HWM_WORD(ctx), HWM_WORD(data)));
}
bool ff_hwm_wrap(uint64_t dst, uint64_t desc, uint64_t ctx, uint64_t *out)
{
    AVFrame *f = HWM_PTR(AVFrame, dst);
    f->buf[0] = av_buffer_create(HWM_PTR(uint8_t, desc), sizeof(HWMapDescriptor),
                                 ff_hwm_descriptor_release, HWM_PTR(void, ctx), 0);
    *out = HWM_WORD(f->buf[0]); return true;
}
bool ff_hwm_unmap_callback(uint64_t desc, uint64_t *out)
{
    *out = HWM_WORD(HWM_PTR(HWMapDescriptor, desc)->unmap); return true;
}
bool ff_hwm_call_unmap(uint64_t callback, uint64_t ctx, uint64_t desc)
{
    ((ff_hwm_unmap_fn)(uintptr_t)callback)(HWM_PTR(AVHWFramesContext, ctx), HWM_PTR(HWMapDescriptor, desc));
    return true;
}
bool ff_hwm_free_source(uint64_t desc)
{
    av_frame_free(&HWM_PTR(HWMapDescriptor, desc)->source); return true;
}
bool ff_hwm_free_owner(uint64_t desc)
{
    av_buffer_unref(&HWM_PTR(HWMapDescriptor, desc)->hw_frames_ctx); return true;
}
bool ff_hwm_free_descriptor(uint64_t desc) { av_free(HWM_PTR(HWMapDescriptor, desc)); return true; }
int ff_hwframe_map_create(AVBufferRef *ref, AVFrame *dst, const AVFrame *src, ff_hwm_unmap_fn unmap, void *priv)
{
    uint64_t result;
    av_assert0(vive_hwmap_create(HWM_WORD(ref), HWM_WORD(dst), HWM_WORD(src), HWM_WORD(unmap),
                                 HWM_WORD(priv), AVERROR(ENOMEM), &result));
    return (int)result;
}

bool ff_hwm_source_of(uint64_t desc, uint64_t *out)
{
    *out = HWM_WORD(HWM_PTR(HWMapDescriptor, desc)->source); return true;
}
bool ff_hwm_frame_replace(uint64_t dst, uint64_t src, uint64_t *status)
{
    *status = HWM_INT(av_frame_replace(HWM_PTR(AVFrame, dst), HWM_PTR(AVFrame, src))); return true;
}
bool ff_hwm_map_callbacks(uint64_t ctx, uint64_t *from, uint64_t *to)
{
    const HWContextType *type = HWM_PTR(FFHWFramesContext, ctx)->hw_type;
    *from = HWM_WORD(type->map_from); *to = HWM_WORD(type->map_to); return true;
}
bool ff_hwm_call_map(uint64_t callback, uint64_t ctx, uint64_t dst, uint64_t src, uint64_t flags, uint64_t *status)
{
    ff_hwm_map_fn map = (ff_hwm_map_fn)(uintptr_t)callback;
    *status = HWM_INT(map(HWM_PTR(AVHWFramesContext, ctx), HWM_PTR(AVFrame, dst), HWM_PTR(const AVFrame, src),
                          (int)flags)); return true;
}
bool ff_hwm_detach(uint64_t dst, uint64_t expected)
{
    AVFrame *f = HWM_PTR(AVFrame, dst);
    av_assert0(!expected || f->hw_frames_ctx == HWM_PTR(AVBufferRef, expected));
    f->hw_frames_ctx = NULL; return true;
}
bool ff_hwm_unref_frame(uint64_t frame) { av_frame_unref(HWM_PTR(AVFrame, frame)); return true; }
bool ff_hwm_restore_state(uint64_t dst, uint64_t ref, uint64_t fmt)
{
    AVFrame *f = HWM_PTR(AVFrame, dst);
    f->hw_frames_ctx = HWM_PTR(AVBufferRef, ref); f->format = (int)fmt; return true;
}
int av_hwframe_map(AVFrame *dst, const AVFrame *src, int flags)
{
    uint64_t result;
    av_assert0(vive_hwmap_map(HWM_WORD(dst), HWM_WORD(src), (unsigned)flags, AVERROR(ENOSYS),
                              AVERROR(EINVAL), &result)); return (int)result;
}
int ff_hwframe_map_replace(AVFrame *dst, const AVFrame *src)
{
    uint64_t result;
    av_assert0(vive_hwmap_replace(HWM_WORD(dst), HWM_WORD(src), &result)); return (int)result;
}

bool ff_hwm_device_of(uint64_t ctx, uint64_t *out)
{
    *out = HWM_WORD(HWM_PTR(AVHWFramesContext, ctx)->device_ctx); return true;
}
bool ff_hwm_publish(uint64_t slot, uint64_t ref)
{
    *HWM_PTR(AVBufferRef *, slot) = HWM_PTR(AVBufferRef, ref); return true;
}
bool ff_hwm_new_context(uint64_t device, uint64_t *out)
{
    *out = HWM_WORD(av_hwframe_ctx_alloc(HWM_PTR(AVBufferRef, device))); return true;
}
bool ff_hwm_set_shape(uint64_t ctx, uint64_t fmt, uint64_t software, uint64_t width, uint64_t height)
{
    AVHWFramesContext *f = HWM_PTR(AVHWFramesContext, ctx);
    f->format = (enum AVPixelFormat)fmt; f->sw_format = (enum AVPixelFormat)software;
    f->width = (int)width; f->height = (int)height; return true;
}
bool ff_hwm_set_parent(uint64_t ctx, uint64_t ref)
{
    HWM_PTR(FFHWFramesContext, ctx)->source_frames = HWM_PTR(AVBufferRef, ref); return true;
}
bool ff_hwm_set_map_flags(uint64_t ctx, uint64_t flags)
{
    HWM_PTR(FFHWFramesContext, ctx)->source_allocation_map_flags = (int)flags; return true;
}
bool ff_hwm_derive_callbacks(uint64_t ctx, uint64_t *from, uint64_t *to)
{
    const HWContextType *type = HWM_PTR(FFHWFramesContext, ctx)->hw_type;
    *from = HWM_WORD(type->frames_derive_from); *to = HWM_WORD(type->frames_derive_to); return true;
}
bool ff_hwm_call_derive(uint64_t callback, uint64_t dst, uint64_t src, uint64_t flags, uint64_t *status)
{
    ff_hwm_derive_fn derive = (ff_hwm_derive_fn)(uintptr_t)callback;
    *status = HWM_INT(derive(HWM_PTR(AVHWFramesContext, dst), HWM_PTR(AVHWFramesContext, src), (int)flags));
    return true;
}
bool ff_hwm_free_parent(uint64_t ctx)
{
    av_buffer_unref(&HWM_PTR(FFHWFramesContext, ctx)->source_frames); return true;
}
bool ff_hwm_free_ref(uint64_t ref)
{
    AVBufferRef *r = HWM_PTR(AVBufferRef, ref); av_buffer_unref(&r); return true;
}
int av_hwframe_ctx_create_derived(AVBufferRef **slot, enum AVPixelFormat fmt, AVBufferRef *device,
                                  AVBufferRef *source, int flags)
{
    uint64_t result;
    av_assert0(vive_hwmap_derive(HWM_WORD(slot), HWM_INT(fmt), HWM_WORD(device), HWM_WORD(source),
                                 (unsigned)flags, AV_HWFRAME_MAP_READ | AV_HWFRAME_MAP_WRITE |
                                 AV_HWFRAME_MAP_OVERWRITE | AV_HWFRAME_MAP_DIRECT, AVERROR(ENOSYS),
                                 AVERROR(ENOMEM), &result));
    return (int)result;
}

#undef HWM_PTR
#undef HWM_WORD
#undef HWM_INT
