/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_device_fields.h"

typedef struct VP9VaJob {
    AVCodecContext *avctx;
    const uint8_t *bytes;
    uint32_t size;
} VP9VaJob;

static uint32_t vp9_va_surface(const AVFrame *f)
{
    return f ? ff_vaapi_get_surface_id((AVFrame *)f) : VA_INVALID_ID;
}

static int vp9_va_picture(VP9VaJob *job, const VP9SharedContext *h, VAAPIDecodePicture *picture)
{
    AVCodecContext *avctx = job->avctx;
    const AVPixFmtDescriptor *fmt = av_pix_fmt_desc_get(avctx->sw_pix_fmt);
    VP9DevicePicture p;
    picture->output_surface = ff_vaapi_get_surface_id(h->frames[CUR_FRAME].tf.f);
    vp9_device_picture(&p, h, fmt, avctx->width, avctx->height, avctx->colorspace, vp9_va_surface, h->h.segmentation.temporal);
    VADecPictureParameterBufferVP9 out = {
        .frame_width = avctx->width, .frame_height = avctx->height,
        .pic_fields.bits = {
            .subsampling_x = fmt->log2_chroma_w, .subsampling_y = fmt->log2_chroma_h,
            .frame_type = p.inter, .show_frame = p.show, .error_resilient_mode = p.f.error_resilient,
            .intra_only = p.f.intra_only, .allow_high_precision_mv = p.high_precision, .mcomp_filter_type = p.filter,
            .frame_parallel_decoding_mode = p.f.parallel, .reset_frame_context = p.f.reset_context,
            .refresh_frame_context = p.f.refresh_context, .frame_context_idx = p.f.context,
            .segmentation_enabled = p.f.segmentation, .segmentation_temporal_update = p.f.temporal,
            .segmentation_update_map = p.f.update_map, .lossless_flag = p.f.lossless,
            .last_ref_frame = p.active[0], .last_ref_frame_sign_bias = p.signs[1],
            .golden_ref_frame = p.active[1], .golden_ref_frame_sign_bias = p.signs[2],
            .alt_ref_frame = p.active[2], .alt_ref_frame_sign_bias = p.signs[3],
        },
        .filter_level = p.f.filter_level, .sharpness_level = p.f.sharpness,
        .log2_tile_rows = p.f.tile_rows_log2, .log2_tile_columns = p.f.tile_cols_log2,
        .frame_header_length_in_bytes = p.f.header_bytes, .first_partition_size = p.f.partition_bytes,
        .profile = p.f.profile, .bit_depth = p.f.depth,
    };
    memcpy(out.reference_frames, p.references, sizeof(p.references));
    VP9_DEVICE_ARRAY(out.mb_segment_tree_probs, p.tree, 0);
    VP9_DEVICE_ARRAY(out.segment_pred_probs, p.prediction, 0);
    return ff_vaapi_decode_make_param_buffer(avctx, picture, VAPictureParameterBufferType, &out, sizeof(out));
}

static int vp9_va_slice(VP9VaJob *job, const VP9SharedContext *h, VAAPIDecodePicture *picture)
{
    uint8_t enabled[8][4], levels[8][4][2];
    int16_t values[8][4], quant[8][4];
    VASliceParameterBufferVP9 out = { .slice_data_size = job->size, .slice_data_flag = VA_SLICE_DATA_FLAG_ALL };
    vp9_device_segments(&h->h, enabled, sizeof(enabled), values, sizeof(values), quant, sizeof(quant), levels, sizeof(levels));
    for (unsigned i = 0; i < 8; i++) {
        VASegmentParameterVP9 *s = &out.seg_param[i];
        s->segment_flags.fields.segment_reference_enabled = enabled[i][2];
        s->segment_flags.fields.segment_reference = values[i][2];
        s->segment_flags.fields.segment_reference_skipped = enabled[i][3];
        s->luma_dc_quant_scale = quant[i][0];
        s->luma_ac_quant_scale = quant[i][1];
        s->chroma_dc_quant_scale = quant[i][2];
        s->chroma_ac_quant_scale = quant[i][3];
        memcpy(s->filter_level, levels[i], sizeof(s->filter_level));
    }
    return ff_vaapi_decode_make_slice_buffer(job->avctx, picture, &out, 1, sizeof(out), job->bytes, job->size);
}

bool ff_vive_vp9_va_buffer(uint64_t handle, uint64_t slice, uint64_t *status)
{
    VP9VaJob *job = (VP9VaJob *)(uintptr_t)handle;
    const VP9SharedContext *h = job->avctx->priv_data;
    VAAPIDecodePicture *picture = h->frames[CUR_FRAME].hwaccel_picture_private;
    *status = (int64_t)(slice ? vp9_va_slice(job, h, picture) : vp9_va_picture(job, h, picture));
    return true;
}

bool ff_vive_vp9_va_cancel(uint64_t handle)
{
    VP9VaJob *job = (VP9VaJob *)(uintptr_t)handle;
    const VP9SharedContext *h = job->avctx->priv_data;
    ff_vaapi_decode_cancel(job->avctx, h->frames[CUR_FRAME].hwaccel_picture_private);
    return true;
}

static int vaapi_vp9_start_frame(AVCodecContext *avctx, const AVBufferRef *ref, const uint8_t *buffer, uint32_t size)
{
    VP9VaJob job = { avctx, buffer, size };
    uint64_t result;
    av_assert0(vive_vp9_va_submit((uintptr_t)&job, 0, &result));
    return (int)(int64_t)result;
}

static int vaapi_vp9_decode_slice(AVCodecContext *avctx, const uint8_t *buffer, uint32_t size)
{
    VP9VaJob job = { avctx, buffer, size };
    uint64_t result;
    av_assert0(vive_vp9_va_submit((uintptr_t)&job, 1, &result));
    return (int)(int64_t)result;
}
