/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vt_session_api.h"
#define VTS(type, raw) ((type *)(uintptr_t)(raw))

static av_unused CMSampleBufferRef videotoolbox_sample_buffer_create(CMFormatDescriptionRef, void *, int);
static av_unused AVVideotoolboxContext *videotoolbox_alloc_context_with_pix_fmt(enum AVPixelFormat, bool);
static void videotoolbox_buffer_release(void *, uint8_t *);
static int videotoolbox_postproc_frame(void *, AVFrame *);

bool ff_vive_vts_decode_data(uint64_t frame, uint64_t *status)
{
    *status = ff_attach_decode_data(VTS(AVFrame, frame));
    return true;
}

bool ff_vive_vts_new_storage(uint64_t *storage)
{
    *storage = (uintptr_t)av_mallocz(sizeof(VTHWFrame));
    return true;
}

bool ff_vive_vts_wrap_storage(uint64_t storage, uint64_t *buffer)
{
    *buffer = (uintptr_t)av_buffer_create(VTS(uint8_t, storage), sizeof(VTHWFrame), videotoolbox_buffer_release, NULL, 0);
    return true;
}

bool ff_vive_vts_free_storage(uint64_t storage)
{
    av_free(VTS(void, storage));
    return true;
}

bool ff_vive_vts_set_storage(uint64_t codec, uint64_t frame, uint64_t buffer)
{
    AVFrame *f = VTS(AVFrame, frame);
    AVCodecContext *c = VTS(AVCodecContext, codec);
    f->buf[0] = VTS(AVBufferRef, buffer);
    ((FrameDecodeData *)f->private_ref)->post_process = videotoolbox_postproc_frame;
    f->width = c->width;
    f->height = c->height;
    f->format = c->pix_fmt;
    return true;
}

bool ff_vive_vts_storage(uint64_t frame, uint64_t *storage)
{
    *storage = (uintptr_t)VTS(AVFrame, frame)->buf[0]->data;
    return true;
}

bool ff_vive_vts_output_pixel(uint64_t storage, uint64_t *pixel)
{
    *pixel = (uintptr_t)VTS(VTHWFrame, storage)->pixbuf;
    return true;
}

bool ff_vive_vts_output_frames(uint64_t storage, uint64_t *frames)
{
    *frames = (uintptr_t)VTS(VTHWFrame, storage)->hw_frames_ctx;
    return true;
}

bool ff_vive_vts_clear_crop(uint64_t frame)
{
    AVFrame *f = VTS(AVFrame, frame);
    f->crop_right = f->crop_left = f->crop_top = f->crop_bottom = 0;
    return true;
}

bool ff_vive_vts_attach_pixel(uint64_t codec, uint64_t pixel, uint64_t frame, uint64_t *status)
{
    *status = av_vt_pixbuf_set_attachments(VTS(AVCodecContext, codec), (CVPixelBufferRef)(uintptr_t)pixel, VTS(AVFrame, frame));
    return true;
}

bool ff_vive_vts_publish_pixel(uint64_t frame, uint64_t pixel)
{
    VTS(AVFrame, frame)->data[3] = VTS(uint8_t, pixel);
    return true;
}

bool ff_vive_vts_use_frames(uint64_t frame, uint64_t frames, uint64_t *found)
{
    AVFrame *f = VTS(AVFrame, frame);
    av_buffer_unref(&f->hw_frames_ctx);
    f->hw_frames_ctx = av_buffer_ref(VTS(AVBufferRef, frames));
    *found = !!f->hw_frames_ctx;
    return true;
}

bool ff_vive_vts_discard(uint64_t codec, uint64_t frame, uint64_t reason)
{
    av_log(VTS(void, codec), AV_LOG_ERROR, "%s\n", reason ? "videotoolbox: invalid state" : "No frame decoded?");
    av_frame_unref(VTS(AVFrame, frame));
    return true;
}

bool ff_vive_vts_receive_info(uint64_t codec, uint64_t frame, uint64_t *valid, uint64_t *filled, uint64_t *pixel, uint64_t *cached)
{
    VTContext *s = VTS(AVCodecContext, codec)->internal->hwaccel_priv_data;
    AVFrame *f = VTS(AVFrame, frame);
    *valid = !!f->buf[0];
    *filled = !!f->data[3];
    *pixel = (uintptr_t)s->frame;
    *cached = (uintptr_t)s->cached_hw_frames_ctx;
    return true;
}

bool ff_vive_vts_dimensions(uint64_t pixel, uint64_t *format, uint64_t *width, uint64_t *height)
{
    CVPixelBufferRef p = (CVPixelBufferRef)(uintptr_t)pixel;
    *format = av_map_videotoolbox_format_to_pixfmt(CVPixelBufferGetPixelFormatType(p));
    *width = CVPixelBufferGetWidth(p);
    *height = CVPixelBufferGetHeight(p);
    return true;
}

bool ff_vive_vts_transfer_pixel(uint64_t codec, uint64_t storage)
{
    VTContext *s = VTS(AVCodecContext, codec)->internal->hwaccel_priv_data;
    VTS(VTHWFrame, storage)->pixbuf = s->frame;
    s->frame = NULL;
    return true;
}

bool ff_vive_vts_cache_info(uint64_t cached, uint64_t *format, uint64_t *width, uint64_t *height)
{
    AVHWFramesContext *c = (AVHWFramesContext *)VTS(AVBufferRef, cached)->data;
    *format = c->sw_format;
    *width = c->width;
    *height = c->height;
    return true;
}

bool ff_vive_vts_alloc_context(uint64_t cached, uint64_t *frames)
{
    AVHWFramesContext *c = (AVHWFramesContext *)VTS(AVBufferRef, cached)->data;
    *frames = (uintptr_t)av_hwframe_ctx_alloc(c->device_ref);
    return true;
}

bool ff_vive_vts_layout(uint64_t codec, uint64_t frames, uint64_t cached, uint64_t format, uint64_t width, uint64_t height)
{
    AVHWFramesContext *new_frames = (AVHWFramesContext *)VTS(AVBufferRef, frames)->data;
    const AVHWFramesContext *old = (AVHWFramesContext *)VTS(AVBufferRef, cached)->data;
    new_frames->format = old->format;
    new_frames->sw_format = format;
    new_frames->width = width;
    new_frames->height = height;
    ((AVVTFramesContext *)new_frames->hwctx)->color_range = VTS(AVCodecContext, codec)->color_range;
    return true;
}

bool ff_vive_vts_init_context(uint64_t frames, uint64_t *status)
{
    *status = av_hwframe_ctx_init(VTS(AVBufferRef, frames));
    return true;
}

bool ff_vive_vts_free_context(uint64_t frames)
{
    AVBufferRef *ref = VTS(AVBufferRef, frames);
    av_buffer_unref(&ref);
    return true;
}

bool ff_vive_vts_replace_cache(uint64_t codec, uint64_t frames)
{
    VTContext *s = VTS(AVCodecContext, codec)->internal->hwaccel_priv_data;
    av_buffer_unref(&s->cached_hw_frames_ctx);
    s->cached_hw_frames_ctx = VTS(AVBufferRef, frames);
    return true;
}

bool ff_vive_vts_reference_context(uint64_t storage, uint64_t frames, uint64_t *found)
{
    VTHWFrame *s = VTS(VTHWFrame, storage);
    av_buffer_unref(&s->hw_frames_ctx);
    s->hw_frames_ctx = av_buffer_ref(VTS(AVBufferRef, frames));
    *found = !!s->hw_frames_ctx;
    return true;
}

bool ff_vive_vts_forget_output_frames(uint64_t storage)
{
    av_buffer_unref(&VTS(VTHWFrame, storage)->hw_frames_ctx);
    return true;
}

bool ff_vive_vts_unref_pixel(uint64_t pixel)
{
    CVPixelBufferRelease((CVPixelBufferRef)(uintptr_t)pixel);
    return true;
}
