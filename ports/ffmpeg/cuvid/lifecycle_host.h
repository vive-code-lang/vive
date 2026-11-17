/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct CuvidStart {
    CuvidDeviceJob device;
    int depth, is422, is444, width, height;
} CuvidStart;

bool ff_vive_cuvid_probe_format(uint64_t handle, uint64_t *status)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    AVCodecContext *avctx = s->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(avctx->pix_fmt);
    s->width = avctx->coded_width ? avctx->coded_width : 1280;
    s->height = avctx->coded_height ? avctx->coded_height : 720;
    s->depth = d && d->nb_components ? d->comp[0].depth : 8;
    s->is444 = d && !d->log2_chroma_w && !d->log2_chroma_h;
#ifdef NVDEC_HAVE_422_SUPPORT
    s->is422 = d && d->log2_chroma_w && !d->log2_chroma_h;
#endif
    enum AVPixelFormat fmts[] = { AV_PIX_FMT_CUDA, AV_PIX_FMT_NONE, AV_PIX_FMT_NONE };
    unsigned row;
    cuvid_software_format(s->depth, s->is422, s->is444, 0, &fmts[1], &row);
    ctx->pkt = avctx->internal->in_pkt;
    int ret = ff_get_format(avctx, fmts);
    if (ret < 0) av_log(avctx, AV_LOG_ERROR, "ff_get_format failed: %d\n", ret);
    else avctx->pix_fmt = ret;
    *status = (int64_t)ret;
    return true;
}

bool ff_vive_cuvid_option(uint64_t handle, uint64_t crop, uint64_t *accepted)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    AVCodecContext *avctx = s->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    const char *opt = crop ? ctx->crop_expr : ctx->resize_expr;
    int v[4] = { crop ? ctx->crop.top : ctx->resize.width, crop ? ctx->crop.bottom : ctx->resize.height,
                 ctx->crop.left, ctx->crop.right };
    av_assert0(vive_cuvid_dimensions((const uint8_t *)opt, strlen(opt), (uint8_t *)v, sizeof(v),
                                     crop ? 4 : 2, HAVE_BIGENDIAN, accepted));
    if (crop) { ctx->crop.top = v[0]; ctx->crop.bottom = v[1]; ctx->crop.left = v[2]; ctx->crop.right = v[3]; }
    else { ctx->resize.width = v[0]; ctx->resize.height = v[1]; }
    if (!*accepted) av_log(avctx, AV_LOG_ERROR, "Invalid %s expressions\n", crop ? "cropping" : "resize");
    return true;
}

bool ff_vive_cuvid_load(uint64_t handle, uint64_t *status)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    AVCodecContext *avctx = s->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    int ret = cuvid_load_functions(&ctx->cvdl, avctx);
    if (ret < 0) av_log(avctx, AV_LOG_ERROR, "Failed loading nvcuvid.\n");
    *status = (int64_t)ret;
    return true;
}

bool ff_vive_cuvid_alloc_queue(uint64_t handle, uint64_t surfaces, uint64_t *status)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    CuvidContext *ctx = s->device.avctx->priv_data;
    ctx->nb_surfaces = surfaces;
    ctx->frame_queue = av_fifo_alloc2(surfaces, sizeof(CuvidParsedFrame), 0);
    *status = ctx->frame_queue ? 0 : (uint64_t)(int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_cuvid_bind_device(uint64_t handle, uint64_t source, uint64_t *status)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    AVCodecContext *avctx = s->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    if (source) {
        AVBufferRef *device = source == 2 ? ((AVHWFramesContext *)ctx->hwframe->data)->device_ref : avctx->hw_device_ctx;
        ctx->hwdevice = av_buffer_ref(device);
        *status = ctx->hwdevice ? 0 : (uint64_t)(int64_t)AVERROR(ENOMEM);
    } else {
        *status = (int64_t)av_hwdevice_ctx_create(&ctx->hwdevice, AV_HWDEVICE_TYPE_CUDA, ctx->cu_gpu, NULL, 0);
    }
    return true;
}

bool ff_vive_cuvid_bind_frames(uint64_t handle, uint64_t supplied, uint64_t *status)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    AVCodecContext *avctx = s->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    ctx->hwframe = supplied ? av_buffer_ref(avctx->hw_frames_ctx) : av_hwframe_ctx_alloc(ctx->hwdevice);
    if (!ctx->hwframe && !supplied) av_log(avctx, AV_LOG_ERROR, "av_hwframe_ctx_alloc failed\n");
    *status = ctx->hwframe ? 0 : (uint64_t)(int64_t)AVERROR(ENOMEM);
    return true;
}

static const uint32_t cuvid_codecs[][2] = {
#if CONFIG_H264_CUVID_DECODER
    { AV_CODEC_ID_H264, cudaVideoCodec_H264 },
#endif
#if CONFIG_HEVC_CUVID_DECODER
    { AV_CODEC_ID_HEVC, cudaVideoCodec_HEVC },
#endif
#if CONFIG_MJPEG_CUVID_DECODER
    { AV_CODEC_ID_MJPEG, cudaVideoCodec_JPEG },
#endif
#if CONFIG_MPEG1_CUVID_DECODER
    { AV_CODEC_ID_MPEG1VIDEO, cudaVideoCodec_MPEG1 },
#endif
#if CONFIG_MPEG2_CUVID_DECODER
    { AV_CODEC_ID_MPEG2VIDEO, cudaVideoCodec_MPEG2 },
#endif
#if CONFIG_MPEG4_CUVID_DECODER
    { AV_CODEC_ID_MPEG4, cudaVideoCodec_MPEG4 },
#endif
#if CONFIG_VP8_CUVID_DECODER
    { AV_CODEC_ID_VP8, cudaVideoCodec_VP8 },
#endif
#if CONFIG_VP9_CUVID_DECODER
    { AV_CODEC_ID_VP9, cudaVideoCodec_VP9 },
#endif
#if CONFIG_VC1_CUVID_DECODER
    { AV_CODEC_ID_VC1, cudaVideoCodec_VC1 },
#endif
#if CONFIG_AV1_CUVID_DECODER && defined(CUVID_HAS_AV1_SUPPORT)
    { AV_CODEC_ID_AV1, cudaVideoCodec_AV1 },
#endif
};

bool ff_vive_cuvid_parser_parameters(uint64_t handle, uint64_t delay, uint64_t *accepted)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    AVCodecContext *avctx = s->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    AVHWFramesContext *frames = (AVHWFramesContext *)ctx->hwframe->data;
    AVCUDADeviceContext *hw = frames->device_ctx->hwctx;
    ctx->cudl = hw->internal->cuda_dl;
    uint64_t type;
    av_assert0(vive_cuvid_sdk_format((const uint8_t *)cuvid_codecs, sizeof(cuvid_codecs),
                                    avctx->codec->id, HAVE_BIGENDIAN, accepted, &type));
    if (!*accepted) av_log(avctx, AV_LOG_ERROR, "Invalid CUVID codec!\n");
    ctx->cuparseinfo = (CUVIDPARSERPARAMS){
        .CodecType = type, .ulMaxNumDecodeSurfaces = 1, .ulMaxDisplayDelay = delay, .pUserData = avctx,
        .pfnSequenceCallback = cuvid_handle_video_sequence, .pfnDecodePicture = cuvid_handle_picture_decode,
        .pfnDisplayPicture = cuvid_handle_picture_display,
    };
    return true;
}

bool ff_vive_cuvid_private_data(uint64_t handle, uint64_t *status)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    AVCodecContext *avctx = s->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    const AVCodecParameters *par = ffcodec(avctx->codec)->bsfs ? avctx->internal->bsf->par_out : NULL;
    const uint8_t *data = par ? par->extradata : avctx->extradata;
    size_t size = par ? par->extradata_size : avctx->extradata_size;
    uint64_t pos, len, allocation;
    av_assert0(vive_cuvid_config_payload(data, size, avctx->codec->id == AV_CODEC_ID_AV1,
               sizeof(*ctx->cuparse_ext), sizeof(ctx->cuparse_ext->raw_seqhdr_data), &pos, &len, &allocation));
    ctx->cuparse_ext = av_mallocz(allocation);
    if (!ctx->cuparse_ext) { *status = (int64_t)AVERROR(ENOMEM); return true; }
    if (len) memcpy(ctx->cuparse_ext->raw_seqhdr_data, data + pos, len);
    ctx->cuparse_ext->format.seqhdr_data_length = len;
    ctx->cuparseinfo.pExtVideoInfo = ctx->cuparse_ext;
    ctx->key_frame = av_calloc(ctx->nb_surfaces, sizeof(*ctx->key_frame));
    *status = ctx->key_frame ? 0 : (uint64_t)(int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_cuvid_probe_device(uint64_t handle, uint64_t *status)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    CuvidContext *ctx = s->device.avctx->priv_data;
    *status = (int64_t)cuvid_test_capabilities(s->device.avctx, &ctx->cuparseinfo,
                                               s->width, s->height, s->depth, s->is422, s->is444);
    return true;
}

bool ff_vive_cuvid_create_parser(uint64_t handle, uint64_t *status)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    AVCodecContext *avctx = s->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    *status = (int64_t)CHECK_CU(ctx->cvdl->cuvidCreateVideoParser(&ctx->cuparser, &ctx->cuparseinfo));
    return true;
}

bool ff_vive_cuvid_parse_header(uint64_t handle, uint64_t *status)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    AVCodecContext *avctx = s->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    CUVIDSOURCEDATAPACKET packet = { .payload = ctx->cuparse_ext->raw_seqhdr_data,
                                     .payload_size = ctx->cuparse_ext->format.seqhdr_data_length };
    *status = packet.payload_size ? (uint64_t)(int64_t)CHECK_CU(ctx->cvdl->cuvidParseVideoData(ctx->cuparser, &packet)) : 0;
    return true;
}

bool ff_vive_cuvid_start_clock(uint64_t handle, uint64_t flushing)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    AVCodecContext *avctx = s->device.avctx;
    CuvidContext *ctx = avctx->priv_data;
    ctx->prev_pts = INT64_MIN;
    if (flushing) ctx->decoder_flushing = 0;
    else if (!avctx->pkt_timebase.num || !avctx->pkt_timebase.den)
        av_log(avctx, AV_LOG_WARNING, "Invalid pkt_timebase, passing timestamps as-is.\n");
    return true;
}

bool ff_vive_cuvid_shutdown(uint64_t handle)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    cuvid_decode_end(s->device.avctx);
    return true;
}

bool ff_vive_cuvid_discard_frames(uint64_t handle, uint64_t *decoder, uint64_t *parser)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    CuvidContext *ctx = s->device.avctx->priv_data;
    av_fifo_reset2(ctx->frame_queue);
    *decoder = !!ctx->cudecoder; *parser = !!ctx->cuparser;
    return true;
}

bool ff_vive_cuvid_drop_handle(uint64_t handle, uint64_t parser)
{
    CuvidStart *s = (CuvidStart *)(uintptr_t)handle;
    CuvidContext *ctx = s->device.avctx->priv_data;
    ff_vive_cuvid_close_handle((uintptr_t)s->device.avctx, parser);
    if (parser) ctx->cuparser = NULL;
    else ctx->cudecoder = NULL;
    return true;
}

static av_cold int cuvid_decode_init(AVCodecContext *avctx)
{
    CuvidContext *ctx = avctx->priv_data;
    CuvidStart job = { .device.avctx = avctx };
    uint64_t status;
    av_assert0(vive_cuvid_open((uintptr_t)&job, !!ctx->resize_expr, !!ctx->crop_expr, !!avctx->hw_frames_ctx,
               !!avctx->hw_device_ctx, (int64_t)ctx->nb_surfaces, CUVID_DEFAULT_NUM_SURFACES,
               !!(avctx->flags & AV_CODEC_FLAG_LOW_DELAY), CUVID_MAX_DISPLAY_DELAY,
               (int64_t)AVERROR(EINVAL), (int64_t)AVERROR_BUG, &status));
    return (int)(int64_t)status;
}

static void cuvid_flush(AVCodecContext *avctx)
{
    CuvidStart job = { .device.avctx = avctx };
    uint64_t status;
    av_assert0(vive_cuvid_flush_session((uintptr_t)&job, &status));
    if ((int64_t)status < 0) av_log(avctx, AV_LOG_ERROR, "CUDA reinit on flush failed\n");
}
