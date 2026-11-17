/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hw_encode_avc.h>

typedef struct HWAParameters {
    const FFHWBaseEncodeContext *base;
    AVCodecContext *av;
    FFHWBaseEncodeH264 *common;
    const FFHWBaseEncodeH264Opts *opts;
    const AVPixFmtDescriptor *fmt;
} HWAParameters;

bool ff_hwa_chroma(uint64_t job, uint64_t *components, uint64_t *hs, uint64_t *vs, uint64_t *depth)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    *components = j->fmt->nb_components;
    *hs = j->fmt->log2_chroma_w;
    *vs = j->fmt->log2_chroma_h;
    *depth = j->fmt->comp[0].depth;
    return true;
}

bool ff_hwa_profile(uint64_t job, uint64_t *id, uint64_t *known, uint64_t *level, uint64_t *gop,
    uint64_t *bdepth, uint64_t *b_per_p)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    *id = j->av->profile;
    *known = j->av->level != AV_LEVEL_UNKNOWN;
    *level = j->av->level;
    *gop = j->base->gop_size;
    *bdepth = j->base->max_b_depth;
    *b_per_p = j->base->b_per_p;
    return true;
}

bool ff_hwa_dimensions(uint64_t job, uint64_t *cols, uint64_t *rows, uint64_t *width,
    uint64_t *height)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    *cols = j->opts->mb_width;
    *rows = j->opts->mb_height;
    *width = j->av->width;
    *height = j->av->height;
    return true;
}

bool ff_hwa_rates(uint64_t job, uint64_t *fnumer, uint64_t *fden, uint64_t *tnumer, uint64_t *tden)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    *fnumer = j->av->framerate.num;
    *fden = j->av->framerate.den;
    *tnumer = j->av->time_base.num;
    *tden = j->av->time_base.den;
    return true;
}

bool ff_hwa_aspect(uint64_t job, uint64_t *numerator, uint64_t *denominator)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    *numerator = j->av->sample_aspect_ratio.num;
    *denominator = j->av->sample_aspect_ratio.den;
    return true;
}

bool ff_hwa_colour(uint64_t job, uint64_t *range, uint64_t *primaries, uint64_t *transfer,
    uint64_t *matrix, uint64_t *location)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    *range = j->av->color_range;
    *primaries = j->av->color_primaries;
    *transfer = j->av->color_trc;
    *matrix = j->av->colorspace;
    *location = j->av->chroma_sample_location;
    return true;
}

bool ff_hwa_encoding(uint64_t job, uint64_t *flags, uint64_t *rate, uint64_t *buffer,
    uint64_t *fullness, uint64_t *cabac, uint64_t *qp)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    *flags = j->opts->flags;
    *rate = j->opts->bit_rate;
    *buffer = j->opts->hrd_buffer_size;
    *fullness = j->opts->initial_buffer_fullness;
    *cabac = j->opts->cabac;
    *qp = j->opts->fixed_qp_idr;
    return true;
}

bool ff_hwa_guess_level(uint64_t profile, uint64_t bitrate, uint64_t fps, uint64_t width,
    uint64_t height, uint64_t dpb, uint64_t *descriptor, uint64_t *idc, uint64_t *constraint3)
{
    const H264LevelDescriptor *row = ff_h264_guess_level(profile, bitrate, fps, width, height, dpb);
    *descriptor = (uintptr_t)row;
    *idc = row ? row->level_idc : 0;
    *constraint3 = row ? row->constraint_set3_flag : 0;
    return true;
}

bool ff_hwa_found_level(uint64_t job, uint64_t descriptor)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    const H264LevelDescriptor *row = (const void *)(uintptr_t)descriptor;
    av_log(j->av, AV_LOG_VERBOSE, "Using level %s.\n", row->name);
    return true;
}

bool ff_hwa_level_overflow(uint64_t job)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    av_log(j->av, AV_LOG_WARNING, "Stream will not conform to any level: using level 6.2.\n");
    return true;
}

bool ff_hwa_write_profile(uint64_t job, uint64_t profile, uint64_t level, uint64_t c1, uint64_t c3,
    uint64_t c4, uint64_t c5, uint64_t dpb)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    H264RawSPS *sps = &j->common->raw_sps;
    sps->profile_idc = profile;
    sps->level_idc = level;
    sps->constraint_set1_flag = c1;
    sps->constraint_set3_flag = c3;
    sps->constraint_set4_flag = c4;
    sps->constraint_set5_flag = c5;
    j->common->dpb_frames = dpb;
    sps->max_num_ref_frames = dpb;
    return true;
}

bool ff_hwa_write_sequence(uint64_t job, uint64_t reference, uint64_t nal, uint64_t chroma,
    uint64_t depth, uint64_t frame_bits, uint64_t poc_type, uint64_t poc_bits, uint64_t cols,
    uint64_t rows, uint64_t progressive, uint64_t direct)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    H264RawSPS *sps = &j->common->raw_sps;
    sps->nal_unit_header.nal_ref_idc = reference;
    sps->nal_unit_header.nal_unit_type = nal;
    sps->chroma_format_idc = chroma;
    sps->bit_depth_luma_minus8 = depth;
    sps->bit_depth_chroma_minus8 = depth;
    sps->log2_max_frame_num_minus4 = frame_bits;
    sps->pic_order_cnt_type = poc_type;
    sps->log2_max_pic_order_cnt_lsb_minus4 = poc_bits;
    sps->pic_width_in_mbs_minus1 = cols;
    sps->pic_height_in_map_units_minus1 = rows;
    sps->frame_mbs_only_flag = progressive;
    sps->direct_8x8_inference_flag = direct;
    return true;
}

bool ff_hwa_write_crop(uint64_t job, uint64_t present, uint64_t right, uint64_t bottom)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    H264RawSPS *sps = &j->common->raw_sps;
    sps->frame_cropping_flag = present;
    sps->frame_crop_right_offset = right;
    sps->frame_crop_bottom_offset = bottom;
    return true;
}

bool ff_hwa_write_aspect(uint64_t job, uint64_t present, uint64_t idc, uint64_t width,
    uint64_t height)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    H264RawVUI *vui = &j->common->raw_sps.vui;
    vui->aspect_ratio_info_present_flag = present;
    vui->aspect_ratio_idc = idc;
    vui->sar_width = width;
    vui->sar_height = height;
    return true;
}

bool ff_hwa_write_colour(uint64_t job, uint64_t present, uint64_t format, uint64_t full,
    uint64_t description, uint64_t signal, uint64_t primaries, uint64_t transfer, uint64_t matrix)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    H264RawSPS *sps = &j->common->raw_sps;
    H264RawVUI *vui = &j->common->raw_sps.vui;
    sps->vui_parameters_present_flag = present;
    vui->video_format = format;
    vui->video_full_range_flag = full;
    vui->colour_description_present_flag = description;
    vui->video_signal_type_present_flag = signal;
    vui->colour_primaries = primaries;
    vui->transfer_characteristics = transfer;
    vui->matrix_coefficients = matrix;
    return true;
}

bool ff_hwa_write_location(uint64_t job, uint64_t present, uint64_t location)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    H264RawVUI *vui = &j->common->raw_sps.vui;
    vui->chroma_loc_info_present_flag = present;
    vui->chroma_sample_loc_type_top_field = location;
    vui->chroma_sample_loc_type_bottom_field = location;
    return true;
}

bool ff_hwa_write_clock(uint64_t job, uint64_t present, uint64_t units, uint64_t scale,
    uint64_t fixed)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    H264RawVUI *vui = &j->common->raw_sps.vui;
    vui->timing_info_present_flag = present;
    vui->num_units_in_tick = units;
    vui->time_scale = scale;
    vui->fixed_frame_rate_flag = fixed;
    return true;
}

bool ff_hwa_write_hrd(uint64_t job, uint64_t present, uint64_t rate_scale, uint64_t rate_value,
    uint64_t size_scale, uint64_t size_value, uint64_t initial_length, uint64_t removal_length,
    uint64_t output_length)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    H264RawVUI *vui = &j->common->raw_sps.vui;
    H264RawHRD *hrd = &j->common->raw_sps.vui.nal_hrd_parameters;
    vui->nal_hrd_parameters_present_flag = present;
    hrd->bit_rate_scale = rate_scale;
    hrd->bit_rate_value_minus1[0] = rate_value;
    hrd->cpb_size_scale = size_scale;
    hrd->cpb_size_value_minus1[0] = size_value;
    hrd->initial_cpb_removal_delay_length_minus1 = initial_length;
    hrd->cpb_removal_delay_length_minus1 = removal_length;
    hrd->dpb_output_delay_length_minus1 = output_length;
    return true;
}

bool ff_hwa_write_period(uint64_t job, uint64_t sps, uint64_t delay, uint64_t offset)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    H264RawSEIBufferingPeriod *period = &j->common->sei_buffering_period;
    period->seq_parameter_set_id = sps;
    period->nal.initial_cpb_removal_delay[0] = delay;
    period->nal.initial_cpb_removal_delay_offset[0] = offset;
    return true;
}

bool ff_hwa_write_low_delay(uint64_t job, uint64_t low_delay)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    H264RawVUI *vui = &j->common->raw_sps.vui;
    vui->low_delay_hrd_flag = low_delay;
    return true;
}

bool ff_hwa_write_restrictions(uint64_t job, uint64_t present, uint64_t mv, uint64_t horizontal,
    uint64_t vertical, uint64_t reorder, uint64_t buffering)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    H264RawVUI *vui = &j->common->raw_sps.vui;
    vui->bitstream_restriction_flag = present;
    vui->motion_vectors_over_pic_boundaries_flag = mv;
    vui->log2_max_mv_length_horizontal = horizontal;
    vui->log2_max_mv_length_vertical = vertical;
    vui->max_num_reorder_frames = reorder;
    vui->max_dec_frame_buffering = buffering;
    return true;
}

bool ff_hwa_write_picture(uint64_t job, uint64_t reference, uint64_t nal, uint64_t entropy,
    uint64_t qp_delta, uint64_t extension, uint64_t transform)
{
    HWAParameters *j = (void *)(uintptr_t)job;
    H264RawPPS *pps = &j->common->raw_pps;
    pps->nal_unit_header.nal_ref_idc = reference;
    pps->nal_unit_header.nal_unit_type = nal;
    pps->entropy_coding_mode_flag = entropy;
    pps->pic_init_qp_minus26 = qp_delta;
    pps->more_rbsp_data = extension;
    pps->transform_8x8_mode_flag = transform;
    return true;
}
