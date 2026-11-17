/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg H.264 parameter sets, Copyright (c) 2003 Michael Niedermayer.
 */
#include <avc_ps_sps.h>
#include <bit_context.h>

typedef struct AVCSpsRead {
    GetBitContext *gb;
    AVCodecContext *avctx;
    H264ParamSets *ps;
    SPS *s;
} AVCSpsRead;

static AVCSpsRead *avc_sps_read(uint64_t job) { return (AVCSpsRead *)(uintptr_t)job; }

bool ff_vive_asps_new(uint64_t job, uint64_t *available)
{
    AVCSpsRead *j = avc_sps_read(job);
    j->s = av_refstruct_allocz(sizeof(*j->s));
    *available = !!j->s;
    return true;
}

bool ff_vive_asps_drop(uint64_t job)
{
    av_refstruct_unref(&avc_sps_read(job)->s);
    return true;
}

bool ff_vive_asps_same(uint64_t job, uint64_t id, uint64_t *same)
{
    AVCSpsRead *j = avc_sps_read(job);
    const SPS *prior = j->ps->sps_list[id];
    *same = prior && !memcmp(prior, j->s, sizeof(*prior));
    return true;
}

bool ff_vive_asps_install(uint64_t job, uint64_t id)
{
    AVCSpsRead *j = avc_sps_read(job);
    remove_sps(j->ps, id);
    j->ps->sps_list[id] = j->s;
    j->s = NULL;
    return true;
}

bool ff_vive_asps_options(uint64_t job, uint64_t *tag, uint64_t *ignore_crop, uint64_t *strict, uint64_t *debug)
{
    AVCodecContext *c = avc_sps_read(job)->avctx;
    *tag = c->codec_tag;
    *ignore_crop = !!(c->flags2 & AV_CODEC_FLAG2_IGNORE_CROP);
    *strict = c->strict_std_compliance >= FF_COMPLIANCE_STRICT;
    *debug = !!(c->debug & FF_DEBUG_PICT_INFO);
    return true;
}

bool ff_vive_asps_save(uint64_t job, uint64_t size)
{
    AVCSpsRead *j = avc_sps_read(job);
    memcpy(j->s->data, j->gb->buffer, size);
    j->s->data_size = size;
    return true;
}

bool ff_vive_asps_append(uint64_t job, uint64_t at, uint64_t value)
{
    SPS *s = avc_sps_read(job)->s;
    s->data[at] = value;
    s->data_size = at + 1;
    return true;
}

bool ff_vive_asps_defaults(uint64_t job, uint64_t id, uint64_t profile, uint64_t level, uint64_t flags,
                           uint64_t offset, uint64_t range, uint64_t matrix, uint64_t flat)
{
    SPS *s = avc_sps_read(job)->s;
    s->sps_id = id;
    s->profile_idc = profile;
    s->level_idc = level;
    s->constraint_set_flags = flags;
    s->time_offset_length = offset;
    s->vui.video_full_range_flag = (int)range;
    s->vui.matrix_coeffs = matrix;
    memset(s->scaling_matrix4, flat, sizeof(s->scaling_matrix4));
    memset(s->scaling_matrix8, flat, sizeof(s->scaling_matrix8));
    return true;
}

bool ff_vive_asps_format(uint64_t job, uint64_t chroma, uint64_t luma, uint64_t depth, uint64_t transform)
{
    SPS *s = avc_sps_read(job)->s;
    s->chroma_format_idc = chroma;
    s->bit_depth_luma = luma;
    s->bit_depth_chroma = depth;
    s->transform_bypass = transform;
    return true;
}

bool ff_vive_asps_scaling(uint64_t job, uint64_t at, uint64_t present, uint64_t *next, uint64_t *result)
{
    AVCSpsRead *j = avc_sps_read(job);
    SPS *s = j->s;
    ff_vive_h26x_at(j->gb, at);
    *result = decode_scaling_matrices(j->gb, s, NULL, 1, present, &s->scaling_matrix_present_mask,
                                      s->scaling_matrix4, s->scaling_matrix8);
    *next = get_bits_count(j->gb);
    return true;
}

bool ff_vive_asps_scaling_present(uint64_t job, uint64_t present)
{
    avc_sps_read(job)->s->scaling_matrix_present = present;
    return true;
}

bool ff_vive_asps_poc(uint64_t job, uint64_t frame, uint64_t mode)
{
    SPS *s = avc_sps_read(job)->s;
    s->log2_max_frame_num = frame;
    s->poc_type = mode;
    return true;
}

bool ff_vive_asps_lsb(uint64_t job, uint64_t width)
{
    avc_sps_read(job)->s->log2_max_poc_lsb = width;
    return true;
}

bool ff_vive_asps_cycle(uint64_t job, uint64_t zero, uint64_t nonref, uint64_t top, uint64_t count)
{
    SPS *s = avc_sps_read(job)->s;
    s->delta_pic_order_always_zero_flag = zero;
    s->offset_for_non_ref_pic = (int32_t)nonref;
    s->offset_for_top_to_bottom_field = (int32_t)top;
    s->poc_cycle_length = count;
    return true;
}

bool ff_vive_asps_ref_offset(uint64_t job, uint64_t i, uint64_t delta)
{
    avc_sps_read(job)->s->offset_for_ref_frame[i] = (int32_t)delta;
    return true;
}

bool ff_vive_asps_geometry(uint64_t job, uint64_t refs, uint64_t gaps, uint64_t width, uint64_t height,
                           uint64_t frame, uint64_t aff)
{
    SPS *s = avc_sps_read(job)->s;
    s->ref_frame_count = refs;
    s->gaps_in_frame_num_allowed_flag = gaps;
    s->mb_width = width;
    s->mb_height = height;
    s->frame_mbs_only_flag = frame;
    s->mb_aff = aff;
    return true;
}

bool ff_vive_asps_image(uint64_t job, uint64_t width, uint64_t height, uint64_t *result)
{
    *result = av_image_check_size(width, height, 0, avc_sps_read(job)->avctx);
    return true;
}

bool ff_vive_asps_crop(uint64_t job, uint64_t direct, uint64_t crop, uint64_t left,
                       uint64_t right, uint64_t top, uint64_t bottom)
{
    SPS *s = avc_sps_read(job)->s;
    s->direct_8x8_inference_flag = direct;
    s->crop = crop;
    s->crop_left = left;
    s->crop_right = right;
    s->crop_top = top;
    s->crop_bottom = bottom;
    return true;
}

bool ff_vive_asps_vui_present(uint64_t job, uint64_t present)
{
    avc_sps_read(job)->s->vui_parameters_present_flag = present;
    return true;
}

bool ff_vive_asps_common_vui(uint64_t job, uint64_t at, uint64_t *next)
{
    AVCSpsRead *j = avc_sps_read(job);
    ff_vive_h26x_at(j->gb, at);
    ff_h2645_decode_common_vui_params(j->gb, &j->s->vui, j->avctx);
    *next = get_bits_count(j->gb);
    return true;
}

bool ff_vive_asps_clock(uint64_t job, uint64_t present, uint64_t tick, uint64_t scale, uint64_t fixed)
{
    SPS *s = avc_sps_read(job)->s;
    s->timing_info_present_flag = present;
    s->num_units_in_tick = tick;
    s->time_scale = scale;
    s->fixed_frame_rate_flag = fixed;
    return true;
}

bool ff_vive_asps_cpb(uint64_t job, uint64_t i, uint64_t rate, uint64_t size)
{
    SPS *s = avc_sps_read(job)->s;
    s->bit_rate_value[i] = rate;
    s->cpb_size_value[i] = size;
    return true;
}

bool ff_vive_asps_hrd_state(uint64_t job, uint64_t count, uint64_t mask, uint64_t scale, uint64_t initial,
                            uint64_t removal, uint64_t output, uint64_t offset)
{
    SPS *s = avc_sps_read(job)->s;
    s->cpb_cnt = count;
    s->cpr_flag = mask;
    s->bit_rate_scale = scale;
    s->initial_cpb_removal_delay_length = initial;
    s->cpb_removal_delay_length = removal;
    s->dpb_output_delay_length = output;
    s->time_offset_length = offset;
    return true;
}

bool ff_vive_asps_vui_flags(uint64_t job, uint64_t nal, uint64_t vcl, uint64_t structure)
{
    SPS *s = avc_sps_read(job)->s;
    s->nal_hrd_parameters_present_flag = nal;
    s->vcl_hrd_parameters_present_flag = vcl;
    s->pic_struct_present_flag = structure;
    return true;
}

bool ff_vive_asps_restriction(uint64_t job, uint64_t restrict_flag, uint64_t reorder, uint64_t buffering)
{
    SPS *s = avc_sps_read(job)->s;
    s->bitstream_restriction_flag = restrict_flag;
    s->num_reorder_frames = reorder;
    s->max_dec_frame_buffering = buffering;
    return true;
}

bool ff_vive_asps_set_reorder(uint64_t job, uint64_t reorder)
{
    avc_sps_read(job)->s->num_reorder_frames = reorder;
    return true;
}

bool ff_vive_asps_summary(uint64_t job, uint64_t *restrict_flag, uint64_t *sar)
{
    SPS *s = avc_sps_read(job)->s;
    *restrict_flag = s->bitstream_restriction_flag;
    *sar = s->vui.sar.den;
    return true;
}

bool ff_vive_asps_default_sar(uint64_t job, uint64_t den)
{
    avc_sps_read(job)->s->vui.sar.den = den;
    return true;
}

bool ff_vive_asps_overread(uint64_t job, uint64_t present, uint64_t warn, uint64_t excess)
{
    AVCSpsRead *j = avc_sps_read(job);
    av_log_once(j->avctx, warn ? AV_LOG_WARNING : AV_LOG_ERROR, AV_LOG_DEBUG,
                &j->ps->overread_warning_printed[present],
                "Overread %s by %d bits\n", present ? "VUI" : "SPS", (int)excess);
    return true;
}

bool ff_vive_asps_log(uint64_t job, uint64_t reason, uint64_t a, uint64_t b, uint64_t c,
                      uint64_t d, uint64_t e, uint64_t f)
{
    AVCodecContext *v = avc_sps_read(job)->avctx;
    switch (reason) {
    case 0: av_log(v, AV_LOG_DEBUG, "Truncating likely oversized SPS\n"); break;
    case 1: av_log(v, AV_LOG_ERROR, "sps_id %u out of range\n", (unsigned)a); break;
    case 2: avpriv_request_sample(v, "chroma_format_idc %u", (unsigned)a); break;
    case 3: av_log(v, AV_LOG_ERROR, "separate color planes are not supported\n"); break;
    case 4: avpriv_request_sample(v, "Different chroma and luma bit depth"); break;
    case 5: av_log(v, AV_LOG_ERROR, "illegal bit depth value (%d, %d)\n", (int)a, (int)b); break;
    case 6: av_log(v, AV_LOG_ERROR, "log2_max_frame_num_minus4 out of range (0-12): %d\n", (int)a); break;
    case 7: av_log(v, AV_LOG_ERROR, "log2_max_poc_lsb (%d) is out of range\n", (int)a); break;
    case 8: av_log(v, AV_LOG_ERROR, "offset_for_non_ref_pic or offset_for_top_to_bottom_field is out of range\n"); break;
    case 9: av_log(v, AV_LOG_ERROR, "poc_cycle_length overflow %d\n", (int)a); break;
    case 10: av_log(v, AV_LOG_ERROR, "offset_for_ref_frame is out of range\n"); break;
    case 11: av_log(v, AV_LOG_ERROR, "illegal POC type %d\n", (int)a); break;
    case 12: av_log(v, AV_LOG_ERROR, "too many reference frames %d\n", (int)a); break;
    case 13: av_log(v, AV_LOG_ERROR, "height overflow\n"); break;
    case 14: av_log(v, AV_LOG_ERROR, "mb_width/height overflow\n"); break;
    case 15: av_log(v, AV_LOG_DEBUG, "discarding sps cropping, original values are l:%d r:%d t:%d b:%d\n", (int)a, (int)b, (int)c, (int)d); break;
    case 16: av_log(v, AV_LOG_ERROR, "cpb_count %d invalid\n", (int)a); break;
    case 17: av_log(v, AV_LOG_WARNING, "Truncated VUI (%d)\n", (int)a); break;
    case 18: av_log(v, AV_LOG_ERROR, "time_scale/num_units_in_tick invalid or unsupported (%u/%u)\n", (unsigned)a, (unsigned)b); break;
    case 19: av_log(v, AV_LOG_ERROR, "Clipping illegal num_reorder_frames %d\n", (int)a); break;
    case 20: av_log(v, AV_LOG_ERROR, "crop values invalid %d %d %d %d / %d %d\n", (int)a, (int)b, (int)c, (int)d, (int)e, (int)f); break;
    }
    return true;
}

bool ff_vive_asps_debug(uint64_t job)
{
    AVCSpsRead *j = avc_sps_read(job);
    SPS *s = j->s;
    static const char csp[4][5] = { "Gray", "420", "422", "444" };
    av_log(j->avctx, AV_LOG_DEBUG,
           "sps:%u profile:%d/%d poc:%d ref:%d %dx%d %s %s crop:%u/%u/%u/%u %s %s %"PRId32"/%"PRId32" b%d reo:%d\n",
           s->sps_id, s->profile_idc, s->level_idc, s->poc_type, s->ref_frame_count, s->mb_width, s->mb_height,
           s->frame_mbs_only_flag ? "FRM" : (s->mb_aff ? "MB-AFF" : "PIC-AFF"),
           s->direct_8x8_inference_flag ? "8B8" : "", s->crop_left, s->crop_right, s->crop_top, s->crop_bottom,
           s->vui_parameters_present_flag ? "VUI" : "", csp[s->chroma_format_idc],
           s->timing_info_present_flag ? s->num_units_in_tick : 0, s->timing_info_present_flag ? s->time_scale : 0,
           s->bit_depth_luma, s->bitstream_restriction_flag ? s->num_reorder_frames : -1);
    return true;
}

int ff_h264_decode_seq_parameter_set(GetBitContext *gb, AVCodecContext *avctx, H264ParamSets *ps, int ignore_truncation)
{
    AVCSpsRead job = { gb, avctx, ps, NULL };
    FFViveH26xBits r = ff_vive_h26x_bits(gb);
    uint64_t next, status;
    if (!vive_avc_ps_sps(r.data, r.bytes, (uintptr_t)&job, r.pos, r.end, r.limit, ignore_truncation,
                         AVERROR_INVALIDDATA, AVERROR(ENOMEM), &next, &status)) {
        av_refstruct_unref(&job.s);
        return AVERROR_BUG;
    }
    ff_vive_h26x_at(gb, next);
    return (int)status;
}
