/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hw_encode_hevc.h>

typedef struct HWEParameters {
    FFHWBaseEncodeContext *base;
    AVCodecContext *codec;
    FFHWBaseEncodeH265 *common;
    const FFHWBaseEncodeH265Opts *opts;
    const AVPixFmtDescriptor *pixel_format;
} HWEParameters;

bool ff_hwe_reset(uint64_t job)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    memset(&j->common->raw_vps, 0, sizeof(j->common->raw_vps));
    memset(&j->common->raw_sps, 0, sizeof(j->common->raw_sps));
    memset(&j->common->raw_pps, 0, sizeof(j->common->raw_pps));
    return true;
}

bool ff_hwe_format(uint64_t job, uint64_t *components, uint64_t *hs, uint64_t *vs, uint64_t *depth)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    j->pixel_format = av_pix_fmt_desc_get(j->base->input_frames->sw_format);
    av_assert0(j->pixel_format);
    *components = j->pixel_format->nb_components;
    *hs = j->pixel_format->log2_chroma_w;
    *vs = j->pixel_format->log2_chroma_h;
    *depth = j->pixel_format->comp[0].depth;
    return true;
}

bool ff_hwe_bad_format(uint64_t job)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    av_log(j->codec, AV_LOG_ERROR, "Chroma format of input pixel format %s is not supported.\n", j->pixel_format->name);
    return true;
}

bool ff_hwe_settings(uint64_t job, uint64_t *profile, uint64_t *level_known, uint64_t *level,
    uint64_t *tier, uint64_t *gop, uint64_t *bdepth, uint64_t *b_per_p)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    *profile = (uint8_t)j->codec->profile;
    *level_known = j->codec->level != AV_LEVEL_UNKNOWN;
    *level = j->codec->level;
    *tier = j->opts->tier;
    *gop = j->base->gop_size;
    *bdepth = j->base->max_b_depth;
    *b_per_p = j->base->b_per_p;
    return true;
}

bool ff_hwe_extents(uint64_t job, uint64_t *surface_w, uint64_t *surface_h, uint64_t *width,
    uint64_t *height)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    *surface_w = j->base->surface_width;
    *surface_h = j->base->surface_height;
    *width = j->codec->width;
    *height = j->codec->height;
    return true;
}

bool ff_hwe_rate(uint64_t job, uint64_t *fnumer, uint64_t *fden, uint64_t *tnumer, uint64_t *tden)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    *fnumer = j->codec->framerate.num;
    *fden = j->codec->framerate.den;
    *tnumer = j->codec->time_base.num;
    *tden = j->codec->time_base.den;
    return true;
}

bool ff_hwe_aspect(uint64_t job, uint64_t *numerator, uint64_t *denominator)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    *numerator = j->codec->sample_aspect_ratio.num;
    *denominator = j->codec->sample_aspect_ratio.den;
    return true;
}

bool ff_hwe_colour(uint64_t job, uint64_t *range, uint64_t *primaries, uint64_t *transfer,
    uint64_t *matrix, uint64_t *location)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    *range = j->codec->color_range;
    *primaries = j->codec->color_primaries;
    *transfer = j->codec->color_trc;
    *matrix = j->codec->colorspace;
    *location = j->codec->chroma_sample_location;
    return true;
}

bool ff_hwe_options(uint64_t job, uint64_t *qp, uint64_t *cu_delta)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    *qp = j->opts->fixed_qp_idr;
    *cu_delta = j->opts->cu_qp_delta_enabled_flag;
    return true;
}

bool ff_hwe_grid(uint64_t job, uint64_t *cols, uint64_t *rows, uint64_t *cblocks, uint64_t *rblocks)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    *cols = j->opts->tile_cols;
    *rows = j->opts->tile_rows;
    *cblocks = j->opts->slice_block_cols;
    *rblocks = j->opts->slice_block_rows;
    return true;
}

bool ff_hwe_tile_size(uint64_t job, uint64_t axis, uint64_t index, uint64_t *size)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    *size = axis ? j->opts->row_height[index] : j->opts->col_width[index];
    return true;
}

bool ff_hwe_headers(uint64_t job, uint64_t vps, uint64_t sps, uint64_t pps, uint64_t temporal)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawPPS *pps_out = &j->common->raw_pps;
    H265RawSPS *sps_out = &j->common->raw_sps;
    H265RawVPS *vps_out = &j->common->raw_vps;
    vps_out->nal_unit_header.nal_unit_type = vps;
    sps_out->nal_unit_header.nal_unit_type = sps;
    pps_out->nal_unit_header.nal_unit_type = pps;
    vps_out->nal_unit_header.nuh_temporal_id_plus1 = temporal;
    sps_out->nal_unit_header.nuh_temporal_id_plus1 = temporal;
    pps_out->nal_unit_header.nuh_temporal_id_plus1 = temporal;
    return true;
}

bool ff_hwe_video(uint64_t job, uint64_t internal, uint64_t available, uint64_t nesting,
    uint64_t buffering, uint64_t reorder, uint64_t included)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawVPS *vps_out = &j->common->raw_vps;
    vps_out->vps_base_layer_internal_flag = internal;
    vps_out->vps_base_layer_available_flag = available;
    vps_out->vps_temporal_id_nesting_flag = nesting;
    vps_out->vps_max_dec_pic_buffering_minus1[0] = buffering;
    vps_out->vps_max_num_reorder_pics[0] = reorder;
    vps_out->layer_id_included_flag[0][0] = included;
    return true;
}

bool ff_hwe_profile(uint64_t job, uint64_t idc, uint64_t tier, uint64_t progressive,
    uint64_t packed_constraint, uint64_t frame_only, uint64_t intra, uint64_t low_rate)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawProfileTierLevel *ptl = &j->common->raw_vps.profile_tier_level;
    ptl->general_profile_idc = idc;
    ptl->general_tier_flag = tier;
    ptl->general_progressive_source_flag = progressive;
    ptl->general_non_packed_constraint_flag = packed_constraint;
    ptl->general_frame_only_constraint_flag = frame_only;
    ptl->general_intra_constraint_flag = intra;
    ptl->general_lower_bit_rate_constraint_flag = low_rate;
    return true;
}

bool ff_hwe_compatible(uint64_t job, uint64_t idc)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    j->common->raw_vps.profile_tier_level.general_profile_compatibility_flag[idc] = 1;
    return true;
}

bool ff_hwe_depth(uint64_t job, uint64_t max14, uint64_t max12, uint64_t max10, uint64_t max8)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawProfileTierLevel *ptl = &j->common->raw_vps.profile_tier_level;
    ptl->general_max_14bit_constraint_flag = max14;
    ptl->general_max_12bit_constraint_flag = max12;
    ptl->general_max_10bit_constraint_flag = max10;
    ptl->general_max_8bit_constraint_flag = max8;
    return true;
}

bool ff_hwe_chroma(uint64_t job, uint64_t max422, uint64_t max420, uint64_t monochrome)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawProfileTierLevel *ptl = &j->common->raw_vps.profile_tier_level;
    ptl->general_max_422chroma_constraint_flag = max422;
    ptl->general_max_420chroma_constraint_flag = max420;
    ptl->general_max_monochrome_constraint_flag = monochrome;
    return true;
}

bool ff_hwe_guess(uint64_t job, uint64_t dpb, uint64_t *handle, uint64_t *level)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    const H265LevelDescriptor *desc = ff_h265_guess_level(&j->common->raw_vps.profile_tier_level,
        j->codec->bit_rate, j->base->surface_width, j->base->surface_height,
        j->opts->nb_slices, j->opts->tile_rows, j->opts->tile_cols, dpb);
    *handle = (uintptr_t)desc;
    *level = desc ? desc->level_idc : 0;
    return true;
}

bool ff_hwe_known_level(uint64_t job, uint64_t handle)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    const H265LevelDescriptor *desc = (const void *)(uintptr_t)handle;
    av_log(j->codec, AV_LOG_VERBOSE, "Using level %s.\n", desc->name);
    return true;
}

bool ff_hwe_high_tier(uint64_t job)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    av_log(j->codec, AV_LOG_VERBOSE, "Stream will not conform to any normal level; using level 8.5.\n");
    return true;
}

bool ff_hwe_level(uint64_t job, uint64_t level, uint64_t tier)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawProfileTierLevel *ptl = &j->common->raw_vps.profile_tier_level;
    ptl->general_level_idc = level;
    ptl->general_tier_flag = tier;
    return true;
}

bool ff_hwe_timing(uint64_t job, uint64_t present, uint64_t units, uint64_t scale, uint64_t proportional)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawVUI *vui = &j->common->raw_sps.vui;
    j->common->raw_vps.vps_timing_info_present_flag = present;
    j->common->raw_vps.vps_num_units_in_tick = units;
    j->common->raw_vps.vps_time_scale = scale;
    j->common->raw_vps.vps_poc_proportional_to_timing_flag = proportional;
    vui->vui_timing_info_present_flag = present;
    vui->vui_num_units_in_tick = units;
    vui->vui_time_scale = scale;
    vui->vui_poc_proportional_to_timing_flag = proportional;
    return true;
}

bool ff_hwe_share_profile(uint64_t job)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    j->common->raw_sps.profile_tier_level = j->common->raw_vps.profile_tier_level;
    return true;
}

bool ff_hwe_sequence(uint64_t job, uint64_t nesting, uint64_t chroma, uint64_t width, uint64_t height,
    uint64_t crop, uint64_t right, uint64_t bottom, uint64_t depth, uint64_t poc, uint64_t buffer,
    uint64_t reorder)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawSPS *sps_out = &j->common->raw_sps;
    sps_out->sps_temporal_id_nesting_flag = nesting;
    sps_out->chroma_format_idc = chroma;
    sps_out->pic_width_in_luma_samples = width;
    sps_out->pic_height_in_luma_samples = height;
    sps_out->conformance_window_flag = crop;
    sps_out->conf_win_right_offset = right;
    sps_out->conf_win_bottom_offset = bottom;
    sps_out->bit_depth_luma_minus8 = depth;
    sps_out->bit_depth_chroma_minus8 = depth;
    sps_out->log2_max_pic_order_cnt_lsb_minus4 = poc;
    sps_out->sps_max_dec_pic_buffering_minus1[0] = buffer;
    sps_out->sps_max_num_reorder_pics[0] = reorder;
    return true;
}

bool ff_hwe_transforms(uint64_t job, uint64_t coding, uint64_t transform, uint64_t inter, uint64_t intra,
    uint64_t amp)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawSPS *sps_out = &j->common->raw_sps;
    sps_out->log2_diff_max_min_luma_coding_block_size = coding;
    sps_out->log2_diff_max_min_luma_transform_block_size = transform;
    sps_out->max_transform_hierarchy_depth_inter = inter;
    sps_out->max_transform_hierarchy_depth_intra = intra;
    sps_out->amp_enabled_flag = amp;
    return true;
}

bool ff_hwe_sample_aspect(uint64_t job, uint64_t present, uint64_t idc, uint64_t width, uint64_t height)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawVUI *vui = &j->common->raw_sps.vui;
    vui->aspect_ratio_info_present_flag = present;
    vui->aspect_ratio_idc = idc;
    vui->sar_width = width;
    vui->sar_height = height;
    return true;
}

bool ff_hwe_visual(uint64_t job, uint64_t present, uint64_t format, uint64_t full, uint64_t description,
    uint64_t signal, uint64_t primaries, uint64_t transfer, uint64_t matrix)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawVUI *vui = &j->common->raw_sps.vui;
    j->common->raw_sps.vui_parameters_present_flag = present;
    vui->video_format = format;
    vui->video_full_range_flag = full;
    vui->colour_description_present_flag = description;
    vui->video_signal_type_present_flag = signal;
    vui->colour_primaries = primaries;
    vui->transfer_characteristics = transfer;
    vui->matrix_coefficients = matrix;
    return true;
}

bool ff_hwe_location(uint64_t job, uint64_t present, uint64_t location)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawVUI *vui = &j->common->raw_sps.vui;
    vui->chroma_loc_info_present_flag = present;
    vui->chroma_sample_loc_type_top_field = location;
    vui->chroma_sample_loc_type_bottom_field = location;
    return true;
}

bool ff_hwe_limits(uint64_t job, uint64_t restricted, uint64_t mv, uint64_t lists, uint64_t horizontal,
    uint64_t vertical)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawVUI *vui = &j->common->raw_sps.vui;
    vui->bitstream_restriction_flag = restricted;
    vui->motion_vectors_over_pic_boundaries_flag = mv;
    vui->restricted_ref_pic_lists_flag = lists;
    vui->log2_max_mv_length_horizontal = horizontal;
    vui->log2_max_mv_length_vertical = vertical;
    return true;
}

bool ff_hwe_picture(uint64_t job, uint64_t qp_delta, uint64_t cu_delta, uint64_t across_slices)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawPPS *pps_out = &j->common->raw_pps;
    pps_out->init_qp_minus26 = qp_delta;
    pps_out->cu_qp_delta_enabled_flag = cu_delta;
    pps_out->pps_loop_filter_across_slices_enabled_flag = across_slices;
    return true;
}

bool ff_hwe_tiles(uint64_t job, uint64_t enabled, uint64_t cols, uint64_t rows, uint64_t uniform,
    uint64_t across_tiles)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawPPS *pps_out = &j->common->raw_pps;
    pps_out->tiles_enabled_flag = enabled;
    pps_out->num_tile_columns_minus1 = cols;
    pps_out->num_tile_rows_minus1 = rows;
    pps_out->uniform_spacing_flag = uniform;
    pps_out->loop_filter_across_tiles_enabled_flag = across_tiles;
    return true;
}

bool ff_hwe_put_tile(uint64_t job, uint64_t axis, uint64_t index, uint64_t size_minus1)
{
    HWEParameters *j = (void *)(uintptr_t)job;
    H265RawPPS *pps_out = &j->common->raw_pps;
    if (axis)
        pps_out->row_height_minus1[index] = size_minus1;
    else
        pps_out->column_width_minus1[index] = size_minus1;
    return true;
}
