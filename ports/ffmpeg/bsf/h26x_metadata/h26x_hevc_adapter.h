/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <h26x_metadata_job.h>

typedef H265RawSPS RawSPS;
typedef H265MetadataContext MetadataContext;
#define META(name) ff_meta_h265_##name
#define TIME_FIELD(field) vui_##field
#define FRAME_ONLY(sps) 1
#define CROP_FIELD(side) conf_win_##side##_offset
#define CROP_FLAG conformance_window_flag
#include <h26x_sps_adapter.h>

META_BASE(h265)
META_NAL(h265, H265RawNALUnitHeader)

bool META(count)(uint64_t h, uint64_t *n)
{
    *n = metadata_job(h)->fragment->nb_units;
    return true;
}

bool META(slice)(uint64_t h, uint64_t i, uint64_t *type, uint64_t *first)
{
    const H265RawSlice *slice = metadata_job(h)->fragment->units[i].content;
    *type = slice->header.slice_type;
    *first = slice->header.first_slice_segment_in_pic_flag;
    return true;
}

bool META(insert)(uint64_t h, uint64_t index, uint64_t type, uint64_t tid, uint64_t layer)
{
    MetadataJob *job = metadata_job(h);
    MetadataContext *ctx = META_CTX(h);
    ctx->aud_nal = (H265RawAUD) {
        .nal_unit_header = { .nal_unit_type = HEVC_NAL_AUD,
                             .nuh_temporal_id_plus1 = tid, .nuh_layer_id = layer },
        .pic_type = type,
    };
    int ret = ff_cbs_insert_unit_content(job->fragment, index, HEVC_NAL_AUD, &ctx->aud_nal, NULL);
    if (ret < 0)
        av_log(job->bsf, AV_LOG_ERROR, "Failed to insert AUD.\n");
    return metadata_result(job, ret);
}

bool META(ticks)(uint64_t h, uint64_t *ticks)
{
    *ticks = META_CTX(h)->num_ticks_poc_diff_one;
    return true;
}

bool META(put_ticks)(uint64_t h, uint64_t ticks)
{
    H265RawSPS *sps = META_SPS(h);
    sps->vui.vui_num_ticks_poc_diff_one_minus1 = ticks;
    sps->vui.vui_poc_proportional_to_timing_flag = 1;
    return true;
}

bool META(clear_ticks)(uint64_t h)
{
    META_SPS(h)->vui.vui_poc_proportional_to_timing_flag = 0;
    return true;
}

bool META(dimensions)(uint64_t h, uint64_t ref, uint64_t *width, uint64_t *height,
                      uint64_t *target_width, uint64_t *target_height)
{
    *width = META_SPS(ref)->pic_width_in_luma_samples;
    *height = META_SPS(ref)->pic_height_in_luma_samples;
    *target_width = META_CTX(h)->width;
    *target_height = META_CTX(h)->height;
    return true;
}

bool META(bad_dimension)(uint64_t h, uint64_t dimension, uint64_t target,
                         uint64_t first, uint64_t last, uint64_t axis)
{
    MetadataJob *job = metadata_job(h);
    const MetadataContext *ctx = META_CTX(h);
    const char *name = axis ? "height" : "width";
    if (target > dimension) {
        av_log(job->bsf, AV_LOG_ERROR, "The %s option value %d is larger than picture %s %d\n",
               name, (int)target, name, (int)dimension);
    } else {
        av_log(job->bsf, AV_LOG_ERROR,
               "Invalid value for crop_%s %d, crop_%s %d, %s after crop %d, with picture %s %d\n",
               axis ? "top" : "left", axis ? ctx->crop_top : ctx->crop_left,
               axis ? "bottom" : "right", axis ? ctx->crop_bottom : ctx->crop_right,
               name, (int)target, name, (int)dimension);
    }
    return metadata_result(job, AVERROR(EINVAL));
}

bool META(vps_info)(uint64_t h, uint64_t *ptl, uint64_t *dpb, uint64_t *hrd)
{
    const H265RawVPS *vps = (const H265RawVPS *)(uintptr_t)h;
    *ptl = (uintptr_t)&vps->profile_tier_level;
    *dpb = vps->vps_max_dec_pic_buffering_minus1[0] + 1;
    *hrd = vps->vps_num_hrd_parameters ? (uintptr_t)&vps->hrd_parameters[0] : 0;
    return true;
}

bool META(sps_info)(uint64_t h, uint64_t *ptl, uint64_t *dpb, uint64_t *hrd,
                    uint64_t *width, uint64_t *height)
{
    const RawSPS *sps = META_SPS(h);
    *ptl = (uintptr_t)&sps->profile_tier_level;
    *dpb = sps->sps_max_dec_pic_buffering_minus1[0] + 1;
    *hrd = sps->vui.vui_hrd_parameters_present_flag ? (uintptr_t)&sps->vui.hrd_parameters : 0;
    *width = sps->pic_width_in_luma_samples;
    *height = sps->pic_height_in_luma_samples;
    return true;
}

bool META(pps_info)(uint64_t h, uint64_t *enabled, uint64_t *rows, uint64_t *cols)
{
    const H265RawPPS *pps = (const H265RawPPS *)(uintptr_t)h;
    *enabled = pps->tiles_enabled_flag;
    *rows = pps->num_tile_rows_minus1 + 1;
    *cols = pps->num_tile_columns_minus1 + 1;
    return true;
}

bool META(hrd)(uint64_t h, uint64_t *nal, uint64_t *vcl, uint64_t *nr, uint64_t *vr,
               uint64_t *scale)
{
    const H265RawHRDParameters *hrd = (const H265RawHRDParameters *)(uintptr_t)h;
    *nal = hrd->nal_hrd_parameters_present_flag;
    *vcl = hrd->vcl_hrd_parameters_present_flag;
    *nr = hrd->nal_sub_layer_hrd_parameters[0].bit_rate_value_minus1[0];
    *vr = hrd->vcl_sub_layer_hrd_parameters[0].bit_rate_value_minus1[0];
    *scale = hrd->bit_rate_scale;
    return true;
}

bool META(guess)(uint64_t h, uint64_t ptl, uint64_t rate, uint64_t w, uint64_t height,
                 uint64_t rows, uint64_t cols, uint64_t dpb, uint64_t *level)
{
    const H265LevelDescriptor *desc = ff_h265_guess_level(
        (const H265RawProfileTierLevel *)(uintptr_t)ptl, rate, w, height, 0, rows, cols, dpb);
    *level = desc ? desc->level_idc : 0;
    if (desc) {
        av_log(metadata_job(h)->bsf, AV_LOG_DEBUG, "Stream appears to conform to level %s.\n",
               desc->name);
        META_CTX(h)->level_guess = *level;
    }
    return true;
}

bool META(warn)(uint64_t h)
{
    MetadataContext *ctx = META_CTX(h);
    if (!ctx->level_warned) {
        av_log(metadata_job(h)->bsf, AV_LOG_WARNING,
               "Unable to determine level of stream: using level 8.5.\n");
        ctx->level_warned = 1;
    }
    return true;
}

bool META(vps_time)(uint64_t h, uint64_t num, uint64_t den)
{
    H265RawVPS *vps = (H265RawVPS *)(uintptr_t)h;
    vps->vps_time_scale = num;
    vps->vps_num_units_in_tick = den;
    vps->vps_timing_info_present_flag = 1;
    return true;
}

bool META(vps_poc)(uint64_t h, uint64_t ticks)
{
    H265RawVPS *vps = (H265RawVPS *)(uintptr_t)h;
    vps->vps_num_ticks_poc_diff_one_minus1 = ticks;
    vps->vps_poc_proportional_to_timing_flag = 1;
    return true;
}

bool META(vps_clear)(uint64_t h)
{
    H265RawVPS *vps = (H265RawVPS *)(uintptr_t)h;
    vps->vps_poc_proportional_to_timing_flag = 0;
    return true;
}

bool META(vps_level)(uint64_t h, uint64_t level)
{
    H265RawVPS *vps = (H265RawVPS *)(uintptr_t)h;
    vps->profile_tier_level.general_level_idc = level;
    return true;
}

bool META(sps_level)(uint64_t h, uint64_t level)
{
    META_SPS(h)->profile_tier_level.general_level_idc = level;
    return true;
}

static int h265_metadata_update_fragment(AVBSFContext *bsf, AVPacket *pkt,
                                         CodedBitstreamFragment *au)
{
    const MetadataContext *ctx = bsf->priv_data;
    MetadataJob job = { bsf, pkt, au, AVERROR_INVALIDDATA };
    return vive_h265_metadata_fragment((uintptr_t)&job, au->nb_units, !!pkt, ctx->aud,
                                       ctx->level, ctx->level_guess) ? 0 : job.error;
}
