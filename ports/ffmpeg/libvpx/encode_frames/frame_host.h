/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Copyright (c) 2010, Google, Inc. FFmpeg libavcodec/libvpxenc.c.
 */
typedef struct VpxEncodeFrame {
    AVCodecContext *avctx;
    VPxContext *ctx;
    const AVFrame *frame;
    AVPacket *out;
    const AVFrameSideData *regions;
    uint64_t flags, next_temporal;
} VpxEncodeFrame;

bool ff_vive_vpx_reconfigure(uint64_t handle, uint64_t *status)
{
    VpxEncodeFrame *e = (VpxEncodeFrame *)(uintptr_t)handle;
    vpx_codec_enc_cfg_t cfg = *e->ctx->encoder.config.enc;
    cfg.rc_max_quantizer = e->avctx->qmax;
    int ret = vpx_codec_enc_config_set(&e->ctx->encoder, &cfg);
    if (ret != VPX_CODEC_OK) log_encoder_error(e->avctx, &e->ctx->encoder, "Error reconfiguring encoder");
    *status = ret == VPX_CODEC_OK ? 0 : (uint64_t)(int64_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_vpx_image(uint64_t handle, uint64_t *available)
{
    VpxEncodeFrame *e = (VpxEncodeFrame *)(uintptr_t)handle;
    const AVFrame *f = e->frame;
    vpx_image_t *img = &e->ctx->rawimg;
    for (unsigned i = 0; i < 3; i++) { img->planes[i] = f->data[i]; img->stride[i] = f->linesize[i]; }
    e->regions = av_frame_get_side_data(f, AV_FRAME_DATA_REGIONS_OF_INTEREST);
    *available = !!e->regions;
    uint64_t range;
#if VPX_IMAGE_ABI_VERSION >= 4
    av_assert0(vive_vpx_image_metadata(f->color_range, img->range, AVCOL_RANGE_MPEG, AVCOL_RANGE_JPEG,
               VPX_CR_STUDIO_RANGE, VPX_CR_FULL_RANGE, f->pict_type == AV_PICTURE_TYPE_I, VPX_EFLAG_FORCE_KF, &range, &e->flags));
    img->range = range;
#else
    av_assert0(vive_vpx_image_metadata(0, 0, 0, 0, 0, 0, f->pict_type == AV_PICTURE_TYPE_I, VPX_EFLAG_FORCE_KF, &range, &e->flags));
#endif
    return true;
}

bool ff_vive_vpx_alpha_image(uint64_t handle, uint64_t *status)
{
    VpxEncodeFrame *e = (VpxEncodeFrame *)(uintptr_t)handle;
    VPxContext *ctx = e->ctx;
    vpx_image_t *img = &ctx->rawimg_alpha;
    int w = e->frame->width, h = e->frame->height;
    uint64_t allocate;
    av_assert0(vive_vpx_alpha_needed(!!img->planes[VPX_PLANE_U], !!img->planes[VPX_PLANE_V], img->d_w, img->d_h, w, h, &allocate));
    if (allocate) {
        av_freep(&img->planes[VPX_PLANE_U]); av_freep(&img->planes[VPX_PLANE_V]);
        vpx_img_wrap(img, ctx->rawimg.bit_depth > 8 ? VPX_IMG_FMT_I42016 : VPX_IMG_FMT_I420, w, h, 1, (uint8_t *)1);
        img->planes[VPX_PLANE_U] = av_malloc_array(img->stride[VPX_PLANE_U], h);
        img->planes[VPX_PLANE_V] = av_malloc_array(img->stride[VPX_PLANE_V], h);
        if (!img->planes[VPX_PLANE_U] || !img->planes[VPX_PLANE_V]) { *status = (int64_t)AVERROR(ENOMEM); return true; }
        av_assert0(vive_vpx_neutral_chroma(img->planes[VPX_PLANE_U], (size_t)img->stride[VPX_PLANE_U] * h,
                   img->planes[VPX_PLANE_V], (size_t)img->stride[VPX_PLANE_V] * h, ctx->rawimg.bit_depth, HAVE_BIGENDIAN));
    }
    img->planes[VPX_PLANE_Y] = e->frame->data[3]; img->stride[VPX_PLANE_Y] = e->frame->linesize[3];
    *status = 0;
    return true;
}

static uint64_t vpx_frame_option(const AVDictionaryEntry *entry)
{
    uint64_t word;
    av_assert0(vive_vpx_unsigned_option((const uint8_t *)entry->value, strlen(entry->value), ULONG_MAX, &word));
    return word;
}

bool ff_vive_vpx_frame_options(uint64_t handle, uint64_t *flags, uint64_t *valid, uint64_t *temporal)
{
    VpxEncodeFrame *e = (VpxEncodeFrame *)(uintptr_t)handle;
    const AVDictionaryEntry *explicit_flags = av_dict_get(e->frame->metadata, "vp8-flags", NULL, 0);
    const AVDictionaryEntry *layer = av_dict_get(e->frame->metadata, "temporal_id", NULL, 0);
    *flags = e->flags | (explicit_flags ? vpx_frame_option(explicit_flags) : 0);
    *valid = !!layer; *temporal = layer ? (uint32_t)vpx_frame_option(layer) : 0;
    return true;
}

bool ff_vive_vpx_ref_config(uint64_t handle, uint64_t *status)
{
    VpxEncodeFrame *e = (VpxEncodeFrame *)(uintptr_t)handle;
    *status = 0;
#if CONFIG_LIBVPX_VP9_ENCODER && defined(VPX_CTRL_VP9E_SET_MAX_INTER_BITRATE_PCT)
    const AVDictionaryEntry *setting = av_dict_get(e->frame->metadata, "ref-frame-config", NULL, 0);
    if (!setting) return true;
    if (!IS_VP9(e->avctx)) {
        av_log(e->avctx, AV_LOG_WARNING, "Ignoring ref-frame-config for a non-VP9 codec\n");
        return true;
    }
    int ret = vpx_parse_ref_frame_config(&e->ctx->ref_frame_config, e->ctx->encoder.config.enc->ss_number_layers, setting->value);
    if (ret < 0) {
        av_log(e->avctx, AV_LOG_WARNING, "Error parsing ref_frame_config option %s.\n", setting->value);
        *status = (int64_t)ret;
    } else codecctl_intp(e->avctx, VP9E_SET_SVC_REF_FRAME_CONFIG, (int *)&e->ctx->ref_frame_config);
#endif
    return true;
}

bool ff_vive_vpx_roi(uint64_t handle)
{
    VpxEncodeFrame *e = (VpxEncodeFrame *)(uintptr_t)handle;
    vpx_apply_roi(e->avctx, e->frame->width, e->frame->height, e->regions);
    return true;
}

bool ff_vive_vpx_remember(uint64_t handle, uint64_t *status)
{
    VpxEncodeFrame *e = (VpxEncodeFrame *)(uintptr_t)handle;
    *status = (int64_t)frame_data_submit(e->avctx, e->ctx->fifo, e->frame);
    return true;
}

bool ff_vive_vpx_set_layers(uint64_t handle, uint64_t flags, uint64_t meta_valid, uint64_t meta_id, uint64_t *result)
{
    VpxEncodeFrame *e = (VpxEncodeFrame *)(uintptr_t)handle;
    VPxContext *ctx = e->ctx;
    const vpx_codec_enc_cfg_t *cfg = ctx->encoder.config.enc;
    int layered = cfg->ts_number_layers > 1 && ctx->ts_layer_flags;
    uint64_t index, valid, temporal;
    av_assert0(vive_vpx_layer_plan((const uint8_t *)ctx->ts_layer_flags, layered ? cfg->ts_periodicity * sizeof(int) : 0,
               (const uint8_t *)cfg->ts_layer_id, sizeof(cfg->ts_layer_id), layered, ctx->current_temporal_idx, cfg->ts_periodicity,
               flags, VPX_EFLAG_FORCE_KF, meta_valid, meta_id, HAVE_BIGENDIAN, &index, result, &valid, &temporal, &e->next_temporal));
    ctx->current_temporal_idx = (int)index;
    if (valid) {
        vpx_svc_layer_id_t layer = { .temporal_layer_id = (int)(uint32_t)temporal };
#ifdef VPX_CTRL_VP9E_SET_MAX_INTER_BITRATE_PCT
        layer.temporal_layer_id_per_spatial[0] = layer.temporal_layer_id;
#endif
        if (IS_VP8(e->avctx)) codecctl_int(e->avctx, VP8E_SET_TEMPORAL_LAYER_ID, layer.temporal_layer_id);
#if CONFIG_LIBVPX_VP9_ENCODER && VPX_ENCODER_ABI_VERSION >= 12
        else if (IS_VP9(e->avctx)) codecctl_intp(e->avctx, VP9E_SET_SVC_LAYER_ID, (int *)&layer);
#endif
    }
    return true;
}

bool ff_vive_vpx_duration(uint64_t handle, uint64_t *ticks)
{
    VpxEncodeFrame *e = (VpxEncodeFrame *)(uintptr_t)handle;
    uint64_t mode;
    av_assert0(vive_vpx_frame_duration(!!e->frame, e->frame ? e->frame->duration : 0, ULONG_MAX,
               (uint32_t)e->avctx->framerate.num, (uint32_t)e->avctx->framerate.den, &mode, ticks));
    if (mode == 1) *ticks = av_rescale_q(1, av_inv_q(e->avctx->framerate), e->avctx->time_base);
    if (mode == 2) av_log(e->avctx, AV_LOG_WARNING, "Frame duration too large: %"PRId64"\n", e->frame->duration);
    return true;
}

bool ff_vive_vpx_encode(uint64_t handle, uint64_t alpha, uint64_t length, uint64_t flags, uint64_t *status)
{
    VpxEncodeFrame *e = (VpxEncodeFrame *)(uintptr_t)handle;
    vpx_codec_ctx_t *encoder = alpha ? &e->ctx->encoder_alpha : &e->ctx->encoder;
    vpx_image_t *image = e->frame ? (alpha ? &e->ctx->rawimg_alpha : &e->ctx->rawimg) : NULL;
    int ret = vpx_codec_encode(encoder, image, e->frame ? e->frame->pts : 0, (unsigned long)length, flags, e->ctx->deadline);
    if (ret != VPX_CODEC_OK) log_encoder_error(e->avctx, encoder, alpha ? "Error encoding alpha frame" : "Error encoding frame");
    *status = ret == VPX_CODEC_OK ? 0 : (uint64_t)(int64_t)AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_vpx_drain(uint64_t handle, uint64_t alpha, uint64_t *size)
{
    VpxEncodeFrame *e = (VpxEncodeFrame *)(uintptr_t)handle;
    VPxContext *c = e->ctx;
    *size = (int64_t)queue_frames(e->avctx, alpha ? &c->encoder_alpha : &c->encoder,
               alpha ? &c->alpha_coded_frame_list : &c->coded_frame_list, alpha ? NULL : e->out);
    return true;
}

bool ff_vive_vpx_paired(uint64_t handle, uint64_t *ready)
{
    VPxContext *c = ((VpxEncodeFrame *)(uintptr_t)handle)->ctx;
    *ready = c->coded_frame_list && c->alpha_coded_frame_list;
    return true;
}

bool ff_vive_vpx_paired_output(uint64_t handle, uint64_t main_size, uint64_t *size)
{
    VpxEncodeFrame *e = (VpxEncodeFrame *)(uintptr_t)handle;
    VPxContext *c = e->ctx;
    av_assert0(!main_size);
    int r = storeframe(e->avctx, c->coded_frame_list, c->alpha_coded_frame_list, e->out);
    if (r >= 0) { vpx_pop_frame(&c->coded_frame_list); vpx_pop_frame(&c->alpha_coded_frame_list); }
    *size = (int64_t)r;
    return true;
}

bool ff_vive_vpx_stats_output(uint64_t handle, uint64_t *status)
{
    VpxEncodeFrame *e = (VpxEncodeFrame *)(uintptr_t)handle;
    unsigned size = AV_BASE64_SIZE(e->ctx->twopass_stats.sz);
    e->avctx->stats_out = av_malloc(size);
    if (!e->avctx->stats_out) {
        av_log(e->avctx, AV_LOG_ERROR, "Stat buffer alloc (%d bytes) failed\n", size); *status = (int64_t)AVERROR(ENOMEM);
    } else {
        av_base64_encode(e->avctx->stats_out, size, e->ctx->twopass_stats.buf, e->ctx->twopass_stats.sz); *status = 0;
    }
    return true;
}

bool ff_vive_vpx_advance(uint64_t handle)
{
    VpxEncodeFrame *e = (VpxEncodeFrame *)(uintptr_t)handle;
    e->ctx->current_temporal_idx = e->next_temporal;
    return true;
}

static int vpx_encode(AVCodecContext *avctx, AVPacket *pkt, const AVFrame *frame, int *got)
{
    VPxContext *ctx = avctx->priv_data;
    VpxEncodeFrame e = { .avctx = avctx, .ctx = ctx, .frame = frame, .out = pkt };
    const vpx_codec_enc_cfg_t *cfg = ctx->encoder.config.enc;
    uint64_t status, produced;
    av_assert0(vive_vpx_encode_frame((uintptr_t)&e, !!frame, ctx->is_alpha, !!(avctx->flags & AV_CODEC_FLAG_PASS1),
               cfg->ts_number_layers > 1 && ctx->ts_layer_flags, (uint32_t)avctx->qmax, cfg->rc_max_quantizer, &status, &produced));
    if (!(int64_t)status) *got = produced;
    return (int)(int64_t)status;
}
