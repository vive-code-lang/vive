/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_device_fields.h"

static uint32_t vp9_nv_surface(const AVFrame *f)
{
    return ff_nvdec_get_ref_idx((AVFrame *)f);
}

bool ff_vive_vp9_nv_open(uint64_t handle, uint64_t *status)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)handle;
    const VP9SharedContext *h = avctx->priv_data;
    *status = (int64_t)ff_nvdec_start_frame(avctx, h->frames[CUR_FRAME].tf.f);
    return true;
}

bool ff_vive_vp9_nv_picture(uint64_t handle)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)handle;
    const VP9SharedContext *h = avctx->priv_data;
    const AVFrame *frame = h->frames[CUR_FRAME].tf.f;
    const FrameDecodeData *fdd = frame->private_ref;
    const NVDECFrame *current = fdd->hwaccel_priv;
    const AVPixFmtDescriptor *fmt = av_pix_fmt_desc_get(avctx->sw_pix_fmt);
    NVDECContext *nv = avctx->internal->hwaccel_priv_data;
    VP9DevicePicture p;
    vp9_device_picture(&p, h, fmt, frame->width, frame->height, avctx->colorspace, vp9_nv_surface, 1);
    nv->pic_params = (CUVIDPICPARAMS) {
        .PicWidthInMbs = p.macro_cols, .FrameHeightInMbs = p.macro_rows, .CurrPicIdx = current->idx,
        .CodecSpecific.vp9 = {
            .width = frame->width, .height = frame->height,
            .LastRefIdx = p.selected[0], .GoldenRefIdx = p.selected[1], .AltRefIdx = p.selected[2],
            .profile = p.f.profile, .frameContextIdx = p.f.context, .frameType = p.inter, .showFrame = p.show,
            .errorResilient = p.f.error_resilient, .frameParallelDecoding = p.f.parallel,
            .subSamplingX = fmt->log2_chroma_w, .subSamplingY = fmt->log2_chroma_h,
            .intraOnly = p.f.intra_only, .allow_high_precision_mv = p.high_precision, .refreshEntropyProbs = p.f.refresh_context,
            .bitDepthMinus8Luma = p.luma_extra, .bitDepthMinus8Chroma = p.chroma_extra,
            .loopFilterLevel = p.f.filter_level, .loopFilterSharpness = p.f.sharpness, .modeRefLfEnabled = p.f.filter_delta,
            .log2_tile_columns = p.f.tile_cols_log2, .log2_tile_rows = p.f.tile_rows_log2,
            .segmentEnabled = p.f.segmentation, .segmentMapUpdate = p.f.update_map,
            .segmentMapTemporalUpdate = p.f.temporal, .segmentFeatureMode = p.f.absolute,
            .qpYAc = p.f.q_ac, .qpYDc = p.f.q_dc, .qpChDc = p.f.uv_dc, .qpChAc = p.f.uv_ac,
            .resetFrameContext = p.f.reset_context, .mcomp_filter_type = p.filter, .colorSpace = p.color,
            .frameTagSize = p.f.header_bytes, .offsetToDctParts = p.f.partition_bytes,
        }
    };
    CUVIDVP9PICPARAMS *out = &nv->pic_params.CodecSpecific.vp9;
    VP9_DEVICE_ARRAY(out->mbModeLfDelta, p.mode_delta, 1);
    VP9_DEVICE_ARRAY(out->mbRefLfDelta, p.reference_delta, 1);
    VP9_DEVICE_ARRAY(out->mb_segment_tree_probs, p.tree, 0);
    VP9_DEVICE_ARRAY(out->segment_pred_probs, p.prediction, 0);
    VP9_DEVICE_ARRAY(out->activeRefIdx, p.active, 0);
    VP9_DEVICE_ARRAY(out->refFrameSignBias, p.signs, 0);
    vp9_device_segments(&h->h, out->segmentFeatureEnable, sizeof(out->segmentFeatureEnable),
                        out->segmentFeatureData, sizeof(out->segmentFeatureData), NULL, 0, NULL, 0);
    return true;
}

static int nvdec_vp9_start_frame(AVCodecContext *avctx, const AVBufferRef *ref, const uint8_t *buffer, uint32_t size)
{
    uint64_t result;
    av_assert0(vive_vp9_nv_start((uintptr_t)avctx, &result));
    return (int)(int64_t)result;
}
