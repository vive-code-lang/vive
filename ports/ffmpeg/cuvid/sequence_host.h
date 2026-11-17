/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct CuvidSequence {
    AVCodecContext *avctx;
    CuvidContext *ctx;
    CUVIDEOFORMAT *format;
    AVHWFramesContext *frames;
    CUVIDDECODECREATEINFO info;
    int old_width, old_height, offered, fields;
} CuvidSequence;

bool ff_vive_cuvid_incoming(uint64_t handle, uint64_t *supported, uint64_t *software)
{
    CuvidSequence *job = (CuvidSequence *)(uintptr_t)handle;
    AVCodecContext *avctx = job->avctx;
    CuvidContext *ctx = job->ctx;
    CUVIDEOFORMAT *f = job->format;
    CUVIDDECODECREATEINFO *out = &job->info;
    uint64_t l, t, r, b, w, h;
    avctx->coded_width = out->ulWidth = f->coded_width;
    avctx->coded_height = out->ulHeight = f->coded_height;
    av_assert0(vive_cuvid_geometry(f->display_area.left, f->display_area.top, f->display_area.right, f->display_area.bottom,
               ctx->crop.left, ctx->crop.top, ctx->crop.right, ctx->crop.bottom, !!ctx->resize_expr,
               ctx->resize.width, ctx->resize.height, &l, &t, &r, &b, &w, &h));
    out->display_area.left = (int16_t)l; out->display_area.top = (int16_t)t;
    out->display_area.right = (int16_t)r; out->display_area.bottom = (int16_t)b;
    avctx->width = out->ulTargetWidth = w; avctx->height = out->ulTargetHeight = h;
    out->target_rect.right = w; out->target_rect.bottom = h;
    enum AVPixelFormat sw;
    unsigned row;
    const CUVIDDECODECAPS *caps[] = { &ctx->caps8, &ctx->caps10, &ctx->caps12 };
    *supported = cuvid_software_format(8 + f->bit_depth_luma_minus8, f->chroma_format == cudaVideoChromaFormat_422,
                 f->chroma_format == cudaVideoChromaFormat_444, 1, &sw, &row) && caps[row]->bIsSupported;
    *software = sw;
    return true;
}

bool ff_vive_cuvid_negotiate(uint64_t handle, uint64_t software, uint64_t *selected, uint64_t *external)
{
    CuvidSequence *job = (CuvidSequence *)(uintptr_t)handle;
    const enum AVPixelFormat fmts[] = { AV_PIX_FMT_CUDA, software, AV_PIX_FMT_NONE };
    AVCodecContext *avctx = job->avctx;
    job->offered = ff_get_format(avctx, fmts);
    *selected = (int64_t)job->offered;
    *external = !!avctx->hw_frames_ctx;
    if (job->offered >= 0) {
        av_log(avctx, AV_LOG_VERBOSE, "Formats: Original: %s | HW: %s | SW: %s\n", av_get_pix_fmt_name(avctx->pix_fmt),
               av_get_pix_fmt_name(job->offered), av_get_pix_fmt_name(avctx->sw_pix_fmt));
        avctx->pix_fmt = job->offered;
    }
    return true;
}

bool ff_vive_cuvid_refresh_frames(uint64_t handle, uint64_t *status)
{
    CuvidSequence *job = (CuvidSequence *)(uintptr_t)handle;
    av_buffer_unref(&job->ctx->hwframe);
    job->ctx->hwframe = av_buffer_ref(job->avctx->hw_frames_ctx);
    *status = job->ctx->hwframe ? 0 : (uint64_t)(int64_t)AVERROR(ENOMEM);
    if (job->ctx->hwframe) job->frames = (AVHWFramesContext *)job->ctx->hwframe->data;
    return true;
}

bool ff_vive_cuvid_describe(uint64_t handle, uint64_t selected, uint64_t *active, uint64_t *old_w, uint64_t *old_h,
                            uint64_t *width, uint64_t *height, uint64_t *chroma, uint64_t *codec)
{
    CuvidSequence *j = (CuvidSequence *)(uintptr_t)handle;
    AVCodecContext *avctx = j->avctx;
    CuvidContext *ctx = j->ctx;
    CUVIDEOFORMAT *f = j->format;
    uint64_t mode, fields, flags, range, rate, num, den;
    ff_set_sar(avctx, av_div_q((AVRational){ f->display_aspect_ratio.x, f->display_aspect_ratio.y },
                               (AVRational){ avctx->width, avctx->height }));
    av_assert0(vive_cuvid_signal(f->progressive_sequence, ctx->deint_mode, cudaVideoDeinterlaceMode_Weave,
               ctx->drop_second_field, (uint32_t)avctx->flags, AV_CODEC_FLAG_INTERLACED_DCT,
               f->video_signal_description.video_full_range_flag, AVCOL_RANGE_MPEG, AVCOL_RANGE_JPEG,
               f->bitrate, avctx->bit_rate, f->frame_rate.numerator, f->frame_rate.denominator,
               avctx->framerate.num, avctx->framerate.den, &mode, &fields, &flags, &range, &rate, &num, &den));
    j->fields = fields; ctx->deint_mode_current = mode; ctx->progressive_sequence = f->progressive_sequence;
    avctx->flags = (int32_t)flags; avctx->color_range = range; avctx->bit_rate = rate;
    avctx->framerate = (AVRational){ num, den };
    avctx->color_primaries = f->video_signal_description.color_primaries;
    avctx->color_trc = f->video_signal_description.transfer_characteristics;
    avctx->colorspace = f->video_signal_description.matrix_coefficients;
    *active = !!ctx->cudecoder; *old_w = j->old_width; *old_h = j->old_height;
    *width = avctx->width; *height = avctx->height;
    *chroma = ctx->chroma_format == f->chroma_format; *codec = ctx->codec_type == f->codec;
    return true;
}

bool ff_vive_cuvid_destroy_decoder(uint64_t handle, uint64_t *status)
{
    CuvidSequence *j = (CuvidSequence *)(uintptr_t)handle;
    AVCodecContext *avctx = j->avctx;
    CuvidContext *ctx = j->ctx;
    av_log(avctx, AV_LOG_TRACE, "Re-initializing decoder\n");
    int ret = CHECK_CU(ctx->cvdl->cuvidDestroyDecoder(ctx->cudecoder));
    if (ret >= 0) ctx->cudecoder = NULL;
    *status = (int64_t)ret;
    return true;
}

bool ff_vive_cuvid_frame_pool(uint64_t handle, uint64_t *existing, uint64_t *w, uint64_t *h, uint64_t *match)
{
    CuvidSequence *j = (CuvidSequence *)(uintptr_t)handle;
    *existing = !!j->frames->pool; *w = j->frames->width; *h = j->frames->height;
    *match = j->frames->format == AV_PIX_FMT_CUDA && j->frames->sw_format == j->avctx->sw_pix_fmt;
    return true;
}

bool ff_vive_cuvid_output_format(uint64_t handle, uint64_t *supported, uint64_t *fields)
{
    CuvidSequence *j = (CuvidSequence *)(uintptr_t)handle;
    j->ctx->chroma_format = j->info.ChromaFormat = j->format->chroma_format;
    j->ctx->codec_type = j->info.CodecType = j->format->codec;
    *supported = cuvid_native_format(j->avctx->sw_pix_fmt, &j->info.OutputFormat);
    *fields = j->fields;
    if (*supported && j->fields)
        j->avctx->framerate = av_mul_q(j->avctx->framerate, (AVRational){ 2, 1 });
    return true;
}

bool ff_vive_cuvid_queue_sizes(uint64_t handle, uint64_t *current, uint64_t *minimum, uint64_t *extra,
                               uint64_t *read, uint64_t *writable, uint64_t *max_decode)
{
    CuvidSequence *j = (CuvidSequence *)(uintptr_t)handle;
    *current = j->ctx->nb_surfaces; *minimum = j->format->min_num_decode_surfaces;
    *extra = (uint32_t)j->avctx->extra_hw_frames;
    *read = av_fifo_can_read(j->ctx->frame_queue); *writable = av_fifo_can_write(j->ctx->frame_queue);
    *max_decode = j->ctx->cuparseinfo.ulMaxNumDecodeSurfaces;
    return true;
}

bool ff_vive_cuvid_reserve(uint64_t handle, uint64_t surfaces, uint64_t grow, uint64_t keys, uint64_t *status)
{
    CuvidSequence *j = (CuvidSequence *)(uintptr_t)handle;
    CuvidContext *ctx = j->ctx;
    ctx->nb_surfaces = surfaces;
    int ret = 0;
    if (grow && av_fifo_grow2(ctx->frame_queue, grow) < 0) {
        av_log(j->avctx, AV_LOG_ERROR, "Failed to grow frame queue on video sequence callback\n");
        ret = AVERROR(ENOMEM);
    } else if (keys && av_reallocp_array(&ctx->key_frame, surfaces, sizeof(*ctx->key_frame)) < 0) {
        av_log(j->avctx, AV_LOG_ERROR, "Failed to grow key frame array on video sequence callback\n");
        ret = AVERROR(ENOMEM);
    }
    *status = (int64_t)ret;
    return true;
}

bool ff_vive_cuvid_create_decoder(uint64_t handle, uint64_t *status)
{
    CuvidSequence *j = (CuvidSequence *)(uintptr_t)handle;
    AVCodecContext *avctx = j->avctx;
    CuvidContext *ctx = j->ctx;
    CUVIDDECODECREATEINFO *p = &j->info;
    p->ulNumDecodeSurfaces = ctx->nb_surfaces; p->ulNumOutputSurfaces = 1;
    p->ulCreationFlags = cudaVideoCreate_PreferCUVID; p->bitDepthMinus8 = j->format->bit_depth_luma_minus8;
    p->DeinterlaceMode = ctx->deint_mode_current;
    *status = (int64_t)CHECK_CU(ctx->cvdl->cuvidCreateDecoder(&ctx->cudecoder, p));
    return true;
}

bool ff_vive_cuvid_initialize_frames(uint64_t handle, uint64_t *status)
{
    CuvidSequence *j = (CuvidSequence *)(uintptr_t)handle;
    j->frames->format = AV_PIX_FMT_CUDA; j->frames->sw_format = j->avctx->sw_pix_fmt;
    j->frames->width = j->avctx->width; j->frames->height = j->avctx->height;
    int ret = av_hwframe_ctx_init(j->ctx->hwframe);
    if (ret < 0) av_log(j->avctx, AV_LOG_ERROR, "av_hwframe_ctx_init failed\n");
    *status = (int64_t)ret;
    return true;
}

bool ff_vive_cuvid_decode_surfaces(uint64_t handle, uint64_t surfaces)
{
    CuvidSequence *j = (CuvidSequence *)(uintptr_t)handle;
    j->ctx->cuparseinfo.ulMaxNumDecodeSurfaces = surfaces;
    return true;
}

bool ff_vive_cuvid_sequence_error(uint64_t handle, uint64_t why)
{
    CuvidSequence *j = (CuvidSequence *)(uintptr_t)handle;
    switch (why) {
    case 0: av_log(j->avctx, AV_LOG_ERROR, "unsupported bit depth: %d\n", j->format->bit_depth_luma_minus8 + 8); break;
    case 1: av_log(j->avctx, AV_LOG_ERROR, "ff_get_format failed: %d\n", j->offered); break;
    case 2:
        av_log(j->avctx, AV_LOG_ERROR, "AVHWFramesContext is already initialized with incompatible parameters\n");
        av_log(j->avctx, AV_LOG_DEBUG, "width: %d <-> %d\nheight: %d <-> %d\nformat: %s <-> cuda\nsw_format: %s <-> %s\n",
               j->frames->width, j->avctx->width, j->frames->height, j->avctx->height, av_get_pix_fmt_name(j->frames->format),
               av_get_pix_fmt_name(j->frames->sw_format), av_get_pix_fmt_name(j->avctx->sw_pix_fmt)); break;
    case 3: av_log(j->avctx, AV_LOG_ERROR, "Unsupported output format: %s\n", av_get_pix_fmt_name(j->avctx->sw_pix_fmt)); break;
    }
    return true;
}

static int CUDAAPI cuvid_handle_video_sequence(void *opaque, CUVIDEOFORMAT *format)
{
    AVCodecContext *avctx = opaque;
    CuvidContext *ctx = avctx->priv_data;
    CuvidSequence job = { .avctx = avctx, .ctx = ctx, .format = format, .frames = (AVHWFramesContext *)ctx->hwframe->data,
                          .old_width = avctx->width, .old_height = avctx->height };
    av_log(avctx, AV_LOG_TRACE, "pfnSequenceCallback, progressive_sequence=%d\n", format->progressive_sequence);
    ctx->internal_error = 0;
    uint64_t reply, error;
    av_assert0(vive_cuvid_sequence((uintptr_t)&job, (int64_t)AVERROR(EINVAL), &reply, &error));
    ctx->internal_error = (int)(int64_t)error;
    return reply;
}
