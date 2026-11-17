/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_device_fields.h"

static uint32_t vp9_vdp_surface(const AVFrame *f)
{
    return f && f->private_ref ? ff_vdpau_get_surface_id((AVFrame *)f) : VDP_INVALID_HANDLE;
}

static int vdpau_vp9_start_frame(AVCodecContext *avctx, const AVBufferRef *ref, const uint8_t *buffer, uint32_t size)
{
    const VP9SharedContext *h = avctx->priv_data;
    struct vdpau_picture_context *pic = h->frames[CUR_FRAME].hwaccel_picture_private;
    VdpPictureInfoVP9 *d = &pic->info.vp9;
    const AVPixFmtDescriptor *fmt = av_pix_fmt_desc_get(avctx->sw_pix_fmt);
    if (!fmt) return AV_PIX_FMT_NONE;
    VP9DevicePicture p;
    vp9_device_picture(&p, h, fmt, avctx->width, avctx->height, avctx->colorspace, vp9_vdp_surface, 1);
    d->width = avctx->width;
    d->height = avctx->height;
    d->lastReference = p.selected[0];
    d->goldenReference = p.selected[1];
    d->altReference = p.selected[2];
    d->profile = p.f.profile;
    d->frameContextIdx = p.f.context;
    d->keyFrame = p.f.keyframe;
    d->showFrame = p.show;
    d->errorResilient = p.f.error_resilient;
    d->frameParallelDecoding = p.f.parallel;
    d->subSamplingX = fmt->log2_chroma_w;
    d->subSamplingY = fmt->log2_chroma_h;
    d->intraOnly = p.f.intra_only;
    d->allowHighPrecisionMv = p.high_precision;
    d->refreshEntropyProbs = p.f.refresh_context;
    d->bitDepthMinus8Luma = p.luma_extra;
    d->bitDepthMinus8Chroma = p.chroma_extra;
    d->loopFilterLevel = p.f.filter_level;
    d->loopFilterSharpness = p.f.sharpness;
    d->modeRefLfEnabled = p.f.filter_delta;
    d->log2TileColumns = p.f.tile_cols_log2;
    d->log2TileRows = p.f.tile_rows_log2;
    d->segmentEnabled = p.f.segmentation;
    d->segmentMapUpdate = p.f.update_map;
    d->segmentMapTemporalUpdate = p.f.temporal;
    d->segmentFeatureMode = p.f.absolute;
    d->qpYAc = p.f.q_ac;
    d->qpYDc = p.f.q_dc;
    d->qpChDc = p.f.uv_dc;
    d->qpChAc = p.f.uv_ac;
    d->resetFrameContext = p.f.reset_context;
    d->mcompFilterType = p.filter;
    d->uncompressedHeaderSize = p.f.header_bytes;
    d->compressedHeaderSize = p.f.partition_bytes;
    d->colorSpace = p.color;
    VP9_DEVICE_ARRAY(d->mbModeLfDelta, p.mode_delta, 1);
    VP9_DEVICE_ARRAY(d->mbRefLfDelta, p.reference_delta, 1);
    VP9_DEVICE_ARRAY(d->mbSegmentTreeProbs, p.tree, 0);
    VP9_DEVICE_ARRAY(d->segmentPredProbs, p.prediction, 0);
    VP9_DEVICE_ARRAY(d->activeRefIdx, p.active, 0);
    VP9_DEVICE_ARRAY(d->refFrameSignBias, p.signs, 0);
    vp9_device_segments(&h->h, d->segmentFeatureEnable, sizeof(d->segmentFeatureEnable),
                        d->segmentFeatureData, sizeof(d->segmentFeatureData), NULL, 0, NULL, 0);
    return ff_vdpau_common_start_frame(pic, buffer, size);
}

typedef struct VP9VdpSlice {
    struct vdpau_picture_context *pic;
    const uint8_t *bytes;
    uint32_t size;
} VP9VdpSlice;

bool ff_vive_vp9_vdp_append(uint64_t handle, uint64_t prefix, uint64_t *status)
{
    static const uint8_t start[] = { 0, 0, 1 };
    VP9VdpSlice *s = (VP9VdpSlice *)(uintptr_t)handle;
    *status = (int64_t)ff_vdpau_add_buffer(s->pic, prefix ? start : s->bytes, prefix ? sizeof(start) : s->size);
    return true;
}

static int vdpau_vp9_decode_slice(AVCodecContext *avctx, const uint8_t *bytes, uint32_t size)
{
    const VP9SharedContext *h = avctx->priv_data;
    VP9VdpSlice job = { h->frames[CUR_FRAME].hwaccel_picture_private, bytes, size };
    uint64_t result;
    av_assert0(vive_vp9_vdp_slice((uintptr_t)&job, &result));
    return (int)(int64_t)result;
}

static av_cold int vdpau_vp9_init(AVCodecContext *avctx)
{
    static const uint32_t profiles[] = { VDP_DECODER_PROFILE_VP9_PROFILE_0, VDP_DECODER_PROFILE_VP9_PROFILE_1,
                                        VDP_DECODER_PROFILE_VP9_PROFILE_2, VDP_DECODER_PROFILE_VP9_PROFILE_3 };
    uint64_t supported, profile;
    av_assert0(vive_vp9_vdp_profile((const uint8_t *)profiles, sizeof(profiles), avctx->profile,
                                    HAVE_BIGENDIAN, &supported, &profile));
    return supported ? ff_vdpau_common_init(avctx, profile, avctx->level) : AVERROR(ENOTSUP);
}
