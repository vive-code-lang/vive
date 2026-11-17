/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Copyright (c) 2010, Google, Inc. FFmpeg libavcodec/libvpxenc.c.
 */
static int set_roi_map(AVCodecContext *avctx, const AVFrameSideData *sd, int width, int height,
                       vpx_roi_map_t *roi, int block, int segments)
{
    static const uint16_t offsets[] = {
        offsetof(AVRegionOfInterest, left), offsetof(AVRegionOfInterest, top),
        offsetof(AVRegionOfInterest, right), offsetof(AVRegionOfInterest, bottom), offsetof(AVRegionOfInterest, qoffset)
    };
    uint8_t mapping[127] = { 0 };
    uint64_t error, full, count, cols, rows;
    *roi = (vpx_roi_map_t){ 0 };
    if (!vive_vpx_roi_segments(sd->data, sd->size, mapping, sizeof(mapping),
            (uint8_t *)roi->delta_q, sizeof(roi->delta_q), offsets[4], segments, HAVE_BIGENDIAN, &error, &full, &count))
        return AVERROR(EINVAL);
    if (error) {
        av_log(avctx, AV_LOG_ERROR, "%s\n", error == 1 ? "Invalid AVRegionOfInterest.self_size." :
                                                       "AVRegionOfInterest.qoffset.den must not be zero.");
        return AVERROR(EINVAL);
    }
    if (full) av_log(avctx, AV_LOG_WARNING,
        "ROI only supports %d segments (and segment 0 is reserved for non-ROIs), skipping the left ones.\n", segments);
    av_assert0(vive_vpx_roi_geometry(width, height, block, &cols, &rows));
    roi->cols = cols; roi->rows = rows;
    roi->roi_map = av_calloc(roi->rows * roi->cols, sizeof(*roi->roi_map));
    if (!roi->roi_map) { av_log(avctx, AV_LOG_ERROR, "roi_map alloc failed.\n"); return AVERROR(ENOMEM); }
    if (!vive_vpx_roi_paint(sd->data, sd->size, mapping, sizeof(mapping), (const uint8_t *)offsets, sizeof(offsets),
                            roi->roi_map, (size_t)roi->rows * roi->cols, width, height, block, count, HAVE_BIGENDIAN)) {
        av_freep(&roi->roi_map); return AVERROR(EINVAL);
    }
    return 0;
}

static int vpx_apply_roi(AVCodecContext *avctx, int w, int h, const AVFrameSideData *sd)
{
    VPxContext *ctx = avctx->priv_data;
    int vp9 = IS_VP9(avctx);
#ifdef VPX_CTRL_VP9E_SET_ROI_MAP
    const int available = 1;
#else
    const int available = 0;
#endif
    uint64_t apply, warn, block, segments;
    av_assert0(vive_vpx_roi_policy(vp9, available, vpx_codec_version(), (uint32_t)ctx->aq_mode, (uint32_t)ctx->cpu_used,
               ctx->deadline, VPX_DL_REALTIME, ctx->roi_warned, &apply, &warn, &block, &segments));
    if (warn) {
        ctx->roi_warned = 1;
        av_log(avctx, AV_LOG_WARNING, "%s\n", warn == 1 ?
               "ROI is not supported, please upgrade libvpx to version >= 1.8.1. You may need to rebuild ffmpeg." :
               "ROI is only enabled when aq_mode is 0, cpu_used >= 5 and deadline is REALTIME, so skipping ROI.");
    }
    if (!apply) return warn == 2 ? AVERROR(EINVAL) : 0;
    vpx_roi_map_t roi;
    int ret = set_roi_map(avctx, sd, w, h, &roi, block, segments);
    if (ret) {
        log_encoder_error(avctx, &ctx->encoder, "Failed to set_roi_map.\n");
        return ret;
    }
#ifdef VPX_CTRL_VP9E_SET_ROI_MAP
    if (vp9) {
        memset(roi.ref_frame, -1, sizeof(roi.ref_frame));
        ret = vpx_codec_control(&ctx->encoder, VP9E_SET_ROI_MAP, &roi);
    } else
#endif
        ret = vpx_codec_control(&ctx->encoder, VP8E_SET_ROI_MAP, &roi);
    if (ret) {
        log_encoder_error(avctx, &ctx->encoder, vp9 ? "Failed to set VP9E_SET_ROI_MAP codec control.\n" :
                                                     "Failed to set VP8E_SET_ROI_MAP codec control.\n");
        ret = AVERROR_INVALIDDATA;
    }
    av_freep(&roi.roi_map);
    return ret;
}
