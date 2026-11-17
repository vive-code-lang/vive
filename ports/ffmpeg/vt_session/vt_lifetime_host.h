/* SPDX-License-Identifier: LGPL-2.1-or-later */

bool ff_vive_vts_lifetime(uint64_t codec, uint64_t *internal, uint64_t *device, uint64_t *frames, uint64_t *legacy)
{
    AVCodecContext *c = VTS(AVCodecContext, codec);
    *internal = (uintptr_t)c->internal->hwaccel_priv_data;
    *device = (uintptr_t)c->hw_device_ctx;
    *frames = (uintptr_t)c->hw_frames_ctx;
    *legacy = (uintptr_t)c->hwaccel_context;
    return true;
}

bool ff_vive_vts_assign_log(uint64_t codec, uint64_t internal)
{
    VTS(VTContext, internal)->logctx = VTS(void, codec);
    return true;
}

bool ff_vive_vts_allocate_private(uint64_t internal, uint64_t *made)
{
    VTContext *s = VTS(VTContext, internal);
    s->vt_ctx = av_mallocz(sizeof(*s->vt_ctx));
    if (s->vt_ctx) s->vt_ctx->cv_pix_fmt_type = kCVPixelFormatType_420YpCbCr8BiPlanarVideoRange;
    *made = !!s->vt_ctx;
    return true;
}

bool ff_vive_vts_device_frames(uint64_t codec, uint64_t device, uint64_t *frame_ctx)
{
    AVCodecContext *c = VTS(AVCodecContext, codec);
    c->hw_frames_ctx = av_hwframe_ctx_alloc(VTS(AVBufferRef, device));
    *frame_ctx = (uintptr_t)c->hw_frames_ctx;
    return true;
}

bool ff_vive_vts_frame_dimensions(uint64_t codec, uint64_t *width, uint64_t *height, uint64_t *coded_width, uint64_t *coded_height, uint64_t *range)
{
    AVCodecContext *c = VTS(AVCodecContext, codec);
    *width = c->width;
    *height = c->height;
    *coded_width = c->coded_width;
    *coded_height = c->coded_height;
    *range = c->color_range;
    return true;
}

bool ff_vive_vts_best_format(uint64_t codec, uint64_t *format)
{
    *format = videotoolbox_best_pixel_format(VTS(AVCodecContext, codec));
    return true;
}

bool ff_vive_vts_set_layout(uint64_t frame_ctx, uint64_t format, uint64_t width, uint64_t height)
{
    AVHWFramesContext *f = (AVHWFramesContext *)VTS(AVBufferRef, frame_ctx)->data;
    f->format = AV_PIX_FMT_VIDEOTOOLBOX;
    f->sw_format = (enum AVPixelFormat)format;
    f->width = width;
    f->height = height;
    return true;
}

bool ff_vive_vts_set_range(uint64_t frame_ctx, uint64_t range)
{
    AVHWFramesContext *f = (AVHWFramesContext *)VTS(AVBufferRef, frame_ctx)->data;
    ((AVVTFramesContext *)f->hwctx)->color_range = (enum AVColorRange)range;
    return true;
}

bool ff_vive_vts_frame_init(uint64_t frame_ctx, uint64_t *rc)
{
    *rc = av_hwframe_ctx_init(VTS(AVBufferRef, frame_ctx));
    return true;
}

bool ff_vive_vts_clear_frames(uint64_t codec)
{
    av_buffer_unref(&VTS(AVCodecContext, codec)->hw_frames_ctx);
    return true;
}

bool ff_vive_vts_cache(uint64_t internal, uint64_t frame_ctx, uint64_t *found)
{
    VTContext *s = VTS(VTContext, internal);
    s->cached_hw_frames_ctx = av_buffer_ref(VTS(AVBufferRef, frame_ctx));
    *found = !!s->cached_hw_frames_ctx;
    return true;
}

bool ff_vive_vts_select_format(uint64_t codec, uint64_t internal, uint64_t frame_ctx, uint64_t *cv)
{
    VTContext *s = VTS(VTContext, internal);
    AVCodecContext *c = VTS(AVCodecContext, codec);
    AVHWFramesContext *f = (AVHWFramesContext *)VTS(AVBufferRef, frame_ctx)->data;
    s->vt_ctx->cv_pix_fmt_type = av_map_videotoolbox_format_from_pixfmt2(f->sw_format, c->color_range == AVCOL_RANGE_JPEG);
    *cv = s->vt_ctx->cv_pix_fmt_type;
    return true;
}

bool ff_vive_vts_report_setup(uint64_t codec, uint64_t frame_ctx, uint64_t why)
{
    AVCodecContext *c = VTS(AVCodecContext, codec);
    if (!why) av_log(c, AV_LOG_ERROR, "Either hw_frames_ctx or hw_device_ctx must be set.\n");
    else {
        AVHWFramesContext *f = (AVHWFramesContext *)VTS(AVBufferRef, frame_ctx)->data;
        const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(f->sw_format);
        av_log(c, AV_LOG_ERROR, "Failed to map underlying FFmpeg pixel format %s (%s range) to a VideoToolbox format!\n",
               d ? d->name : "<unknown>", av_color_range_name(c->color_range));
    }
    return true;
}

bool ff_vive_vts_allocated(uint64_t internal, uint64_t *local)
{
    *local = (uintptr_t)VTS(VTContext, internal)->vt_ctx;
    return true;
}

bool ff_vive_vts_free_stream(uint64_t internal)
{
    av_freep(&VTS(VTContext, internal)->bitstream);
    return true;
}

bool ff_vive_vts_free_cache(uint64_t internal)
{
    av_buffer_unref(&VTS(VTContext, internal)->cached_hw_frames_ctx);
    return true;
}

bool ff_vive_vts_free_private(uint64_t internal)
{
    av_freep(&VTS(VTContext, internal)->vt_ctx);
    return true;
}
