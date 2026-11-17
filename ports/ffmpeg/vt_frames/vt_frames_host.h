/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vt_frames_api.h"

static void vt_unmap(AVHWFramesContext *, HWMapDescriptor *);
static AVBufferRef *vt_pool_alloc_buffer(void *, size_t);
static int vt_pixbuf_set_attachments(void *, CVPixelBufferRef, const AVFrame *);
static void videotoolbox_buffer_release(void *, uint8_t *);

#define VTF_AS(type, value) ((type *)(uintptr_t)(value))

bool ff_vive_vtf_pixel_entry(uint64_t row, uint64_t *cv, uint64_t *full, uint64_t *format)
{
    *cv = cv_pix_fmts[row].cv_fmt;
    *full = cv_pix_fmts[row].full_range;
    *format = cv_pix_fmts[row].pix_fmt;
    return true;
}

bool ff_vive_vtf_supported(uint64_t row, uint64_t *format)
{
    *format = supported_formats[row];
    return true;
}

bool ff_vive_vtf_constraint_list(uint64_t report, uint64_t hardware, uint64_t length, uint64_t *buffer)
{
    AVHWFramesConstraints *c = VTF_AS(AVHWFramesConstraints, report);
    enum AVPixelFormat *list = av_malloc_array(length, sizeof(*list));
    if (hardware == 2) {
        if (list) *VTF_AS(enum AVPixelFormat *, report) = list;
    }
    else if (hardware) c->valid_hw_formats = list;
    else c->valid_sw_formats = list;
    *buffer = (uintptr_t)list;
    return true;
}

bool ff_vive_vtf_put_format(uint64_t buffer, uint64_t row, uint64_t format)
{
    VTF_AS(enum AVPixelFormat, buffer)[row] = (enum AVPixelFormat)format;
    return true;
}

static int vt_frames_get_constraints(AVHWDeviceContext *ctx, const void *config, AVHWFramesConstraints *out)
{
    uint64_t status;
    return vive_vt_constraints((uintptr_t)out, FF_ARRAY_ELEMS(supported_formats), AV_PIX_FMT_VIDEOTOOLBOX,
                               AV_PIX_FMT_NONE, AVERROR(ENOMEM), &status) ? (int)status : AVERROR_BUG;
}

enum AVPixelFormat av_map_videotoolbox_format_to_pixfmt(uint32_t cv_fmt)
{
    uint64_t format;
    return vive_vt_from_cv(cv_fmt, FF_ARRAY_ELEMS(cv_pix_fmts), AV_PIX_FMT_NONE, &format) ?
           (enum AVPixelFormat)format : AV_PIX_FMT_NONE;
}

static uint32_t vt_format_from_pixfmt(enum AVPixelFormat pix_fmt, enum AVColorRange range)
{
    uint64_t cv;
    return vive_vt_to_cv(pix_fmt, range, AVCOL_RANGE_UNSPECIFIED, AVCOL_RANGE_JPEG,
                         FF_ARRAY_ELEMS(cv_pix_fmts), &cv) ? (uint32_t)cv : 0;
}

bool ff_vive_vtf_pool_context(uint64_t frames, uint64_t *sw, uint64_t *width, uint64_t *height,
                              uint64_t *range, uint64_t *custom)
{
    AVHWFramesContext *ctx = VTF_AS(AVHWFramesContext, frames);
    *sw = ctx->sw_format;
    *width = ctx->width;
    *height = ctx->height;
    *range = ((VTFramesContext *)ctx->hwctx)->p.color_range;
    *custom = !!ctx->pool;
    return true;
}

bool ff_vive_vtf_internal_pool(uint64_t frames, uint64_t *made)
{
    AVHWFramesContext *ctx = VTF_AS(AVHWFramesContext, frames);
    ffhwframesctx(ctx)->pool_internal = av_buffer_pool_init2(sizeof(CVPixelBufferRef), ctx,
                                                            vt_pool_alloc_buffer, NULL);
    *made = !!ffhwframesctx(ctx)->pool_internal;
    return true;
}

bool ff_vive_vtf_dictionary(uint64_t capacity, uint64_t *dict)
{
    *dict = (uintptr_t)CFDictionaryCreateMutable(NULL, capacity, &kCFTypeDictionaryKeyCallBacks,
                                                 &kCFTypeDictionaryValueCallBacks);
    return true;
}

bool ff_vive_vtf_number(uint64_t integer, uint64_t *cf)
{
    int32_t value = integer;
    *cf = (uintptr_t)CFNumberCreate(NULL, kCFNumberSInt32Type, &value);
    return true;
}

bool ff_vive_vtf_entry(uint64_t dict, uint64_t key, uint64_t value)
{
    const CFStringRef keys[] = {kCVPixelBufferPixelFormatTypeKey, kCVPixelBufferIOSurfacePropertiesKey,
                                kCVPixelBufferWidthKey, kCVPixelBufferHeightKey};
    CFDictionarySetValue((CFMutableDictionaryRef)(uintptr_t)dict, keys[key], VTF_AS(void, value));
    return true;
}

bool ff_vive_vtf_release(uint64_t cf)
{
    CFRelease(VTF_AS(void, cf));
    return true;
}

bool ff_vive_vtf_create_pool(uint64_t frames, uint64_t dict, uint64_t *cv_status)
{
    AVHWFramesContext *ctx = VTF_AS(AVHWFramesContext, frames);
    VTFramesContext *fctx = ctx->hwctx;
    *cv_status = CVPixelBufferPoolCreate(NULL, NULL, (CFDictionaryRef)(uintptr_t)dict, &fctx->pool);
    return true;
}

bool ff_vive_vtf_pool_error(uint64_t frames, uint64_t which, uint64_t code)
{
    void *ctx = VTF_AS(void, frames);
    if (!which) av_log(ctx, AV_LOG_ERROR, "Pixel format '%s' is not supported\n", av_get_pix_fmt_name(code));
    else if (which == 1) av_log(ctx, AV_LOG_ERROR, "Error creating CVPixelBufferPool: %d\n", (int)code);
    else av_log(ctx, AV_LOG_ERROR, "Failed to create pixel buffer from pool: %d\n", (int)code);
    return true;
}

bool ff_vive_vtf_pool_handle(uint64_t frames, uint64_t *pool)
{
    *pool = (uintptr_t)((VTFramesContext *)VTF_AS(AVHWFramesContext, frames)->hwctx)->pool;
    return true;
}

bool ff_vive_vtf_clear_pool(uint64_t frames)
{
    ((VTFramesContext *)VTF_AS(AVHWFramesContext, frames)->hwctx)->pool = NULL;
    return true;
}

bool ff_vive_vtf_new_pixel(uint64_t frames, uint64_t *pixel, uint64_t *cv_status)
{
    VTFramesContext *fctx = VTF_AS(AVHWFramesContext, frames)->hwctx;
    CVPixelBufferRef cv = NULL;
    *cv_status = CVPixelBufferPoolCreatePixelBuffer(NULL, fctx->pool, &cv);
    *pixel = (uintptr_t)cv;
    return true;
}

bool ff_vive_vtf_wrap_pixel(uint64_t pixel, uint64_t size, uint64_t *buffer)
{
    *buffer = (uintptr_t)av_buffer_create(VTF_AS(uint8_t, pixel), size, videotoolbox_buffer_release, NULL, 0);
    return true;
}

bool ff_vive_vtf_release_pixel(uint64_t pixel)
{
    CVPixelBufferRelease((CVPixelBufferRef)(uintptr_t)pixel);
    return true;
}

bool ff_vive_vtf_get_frame_buffer(uint64_t frames, uint64_t frame, uint64_t *found)
{
    AVFrame *f = VTF_AS(AVFrame, frame);
    f->buf[0] = av_buffer_pool_get(VTF_AS(AVHWFramesContext, frames)->pool);
    *found = !!f->buf[0];
    return true;
}

bool ff_vive_vtf_bind_frame(uint64_t frames, uint64_t frame)
{
    AVFrame *f = VTF_AS(AVFrame, frame);
    AVHWFramesContext *ctx = VTF_AS(AVHWFramesContext, frames);
    f->data[3] = f->buf[0]->data;
    f->format = AV_PIX_FMT_VIDEOTOOLBOX;
    f->width = ctx->width;
    f->height = ctx->height;
    return true;
}

static AVBufferRef *vt_pool_alloc_buffer(void *opaque, size_t size)
{
    uint64_t buffer;
    return vive_vt_pool_buffer((uintptr_t)opaque, size, &buffer) ? VTF_AS(AVBufferRef, buffer) : NULL;
}

static void vt_frames_uninit(AVHWFramesContext *ctx)
{
    vive_vt_pool_finish((uintptr_t)ctx);
}

static int vt_frames_init(AVHWFramesContext *ctx)
{
    uint64_t rc;
    return vive_vt_pool_init((uintptr_t)ctx, FF_ARRAY_ELEMS(supported_formats), FF_ARRAY_ELEMS(cv_pix_fmts),
                             AVCOL_RANGE_UNSPECIFIED, AVCOL_RANGE_JPEG, AVERROR(ENOSYS), AVERROR(ENOMEM),
                             AVERROR_EXTERNAL, &rc) ? (int)rc : AVERROR_BUG;
}

static int vt_get_buffer(AVHWFramesContext *ctx, AVFrame *frame)
{
    uint64_t rc;
    return vive_vt_frame_get((uintptr_t)ctx, (uintptr_t)frame, AVERROR(ENOMEM), &rc) ? (int)rc : AVERROR_BUG;
}

static int vt_transfer_get_formats(AVHWFramesContext *ctx, enum AVHWFrameTransferDirection dir,
                                   enum AVPixelFormat **formats)
{
    uint64_t rc;
    return vive_vt_transfer_formats((uintptr_t)formats, ctx->sw_format, AV_PIX_FMT_NONE,
                                    AVERROR(ENOMEM), &rc) ? (int)rc : AVERROR_BUG;
}

bool ff_vive_vtf_device_error(uint64_t ctx)
{
    av_log(VTF_AS(void, ctx), AV_LOG_ERROR, "Device selection unsupported.\n");
    return true;
}

static int vt_device_create(AVHWDeviceContext *ctx, const char *device, AVDictionary *opts, int flags)
{
    uint64_t rc;
    return vive_vt_device_open((uintptr_t)ctx, device ? (uint8_t)*device : 0,
                               AVERROR_UNKNOWN, &rc) ? (int)rc : AVERROR_BUG;
}
