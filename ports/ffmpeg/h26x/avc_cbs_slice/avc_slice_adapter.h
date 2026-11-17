/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_SLICE_ADAPTER_H
#define VIVE_AVC_SLICE_ADAPTER_H
#include <vive_avc_cbs_slice.h>
#include <syntax_field.h>

typedef struct AVCSliceSyntax {
    FFViveCBSSyntax io;
    H264RawSliceHeader *slice;
    int (*header)(struct AVCSliceSyntax *, unsigned);
} AVCSliceSyntax;

static AVCSliceSyntax *avc_slice_job(uint64_t handle)
{
    return (AVCSliceSyntax *)(uintptr_t)handle;
}

static CodedBitstreamH264Context *avc_slice_context(uint64_t handle)
{
    return avc_slice_job(handle)->io.ctx->priv_data;
}

#define AVCS_FIELD(symbol, member, label, nsubs)                                       \
bool ff_avcs_field_##symbol(uint64_t handle, uint64_t i, uint64_t j, uint64_t coding,   \
                            uint64_t width, uint64_t low, uint64_t high, uint64_t *out)  \
{                                                                                      \
    AVCSliceSyntax *s = avc_slice_job(handle);                                               \
    const int subs[3] = { nsubs, i, j };                                                \
    int64_t value = s->io.gb ? 0 : s->slice->member;                                    \
    if (!ffv_cbs_syntax_field(&s->io, coding, width, label, nsubs ? subs : NULL,         \
                              low, high, &value))                                       \
        return false;                                                                   \
    if (s->io.gb)                                                                       \
        s->slice->member = value;                                                       \
    *out = s->slice->member;                                                            \
    return true;                                                                        \
}
#include "avc_slice_members.inc"
#undef AVCS_FIELD

bool ff_avcs_nal_header(uint64_t h, uint64_t mask, uint64_t *kind, uint64_t *ref, uint64_t *previous)
{
    AVCSliceSyntax *j = avc_slice_job(h);
    ff_cbs_trace_header(j->io.ctx, "Slice Header");
    j->io.error = j->header(j, mask);
    if (j->io.error < 0)
        return false;
    *kind = j->slice->nal_unit_header.nal_unit_type;
    *ref = j->slice->nal_unit_header.nal_ref_idc;
    *previous = avc_slice_context(h)->last_slice_nal_unit_type;
    return true;
}

bool ff_avcs_reject(uint64_t h, uint64_t why, uint64_t value)
{
    static const char *const messages[] = {
        "Auxiliary slice is not decodable without the main picture in the same access unit.\n",
        "Invalid slice type %d for IDR picture.\n",
        "PPS id %d not available.\n",
        "SPS id %d not available.\n",
        "Too many memory management control operations.\n",
    };
    AVCSliceSyntax *j = avc_slice_job(h);
    av_log(j->io.ctx->log_ctx, AV_LOG_ERROR, messages[why], (int)value);
    j->io.error = AVERROR_INVALIDDATA;
    return true;
}

bool ff_avcs_pps_lookup(uint64_t h, uint64_t id, uint64_t *out)
{
    *out = (uintptr_t)avc_slice_context(h)->pps[id];
    return true;
}

bool ff_avcs_activate_pps(uint64_t h, uint64_t pps, uint64_t *seq)
{
    const H264RawPPS *value = (const H264RawPPS *)(uintptr_t)pps;
    avc_slice_context(h)->active_pps = value;
    *seq = value->seq_parameter_set_id;
    return true;
}

bool ff_avcs_sps_lookup(uint64_t h, uint64_t id, uint64_t *out)
{
    *out = (uintptr_t)avc_slice_context(h)->sps[id];
    return true;
}

bool ff_avcs_activate_sps(uint64_t h, uint64_t sps)
{
    avc_slice_context(h)->active_sps = (const H264RawSPS *)(uintptr_t)sps;
    return true;
}

bool ff_avcs_remember_nal(uint64_t h, uint64_t kind)
{
    avc_slice_context(h)->last_slice_nal_unit_type = kind;
    return true;
}

bool ff_avcs_frame_fields(uint64_t object, uint64_t *separate, uint64_t *chroma, uint64_t *depth,
                          uint64_t *refs, uint64_t *frame_log, uint64_t *frames_only)
{
    const H264RawSPS *s = (const H264RawSPS *)(uintptr_t)object;
    *separate = s->separate_colour_plane_flag;
    *chroma = s->chroma_format_idc;
    *depth = s->bit_depth_luma_minus8;
    *refs = s->max_num_ref_frames;
    *frame_log = s->log2_max_frame_num_minus4;
    *frames_only = s->frame_mbs_only_flag;
    return true;
}

bool ff_avcs_poc_fields(uint64_t object, uint64_t *type, uint64_t *log2_minus4, uint64_t *zero)
{
    const H264RawSPS *s = (const H264RawSPS *)(uintptr_t)object;
    *type = s->pic_order_cnt_type;
    *log2_minus4 = s->log2_max_pic_order_cnt_lsb_minus4;
    *zero = s->delta_pic_order_always_zero_flag;
    return true;
}

bool ff_avcs_picture_fields(uint64_t object, uint64_t *bottom, uint64_t *redundant,
                            uint64_t *entropy, uint64_t *deblock)
{
    const H264RawPPS *p = (const H264RawPPS *)(uintptr_t)object;
    *bottom = p->bottom_field_pic_order_in_frame_present_flag;
    *redundant = p->redundant_pic_cnt_present_flag;
    *entropy = p->entropy_coding_mode_flag;
    *deblock = p->deblocking_filter_control_present_flag;
    return true;
}

bool ff_avcs_pred_fields(uint64_t object, uint64_t *l0, uint64_t *l1, uint64_t *weighted, uint64_t *bipred)
{
    const H264RawPPS *p = (const H264RawPPS *)(uintptr_t)object;
    *l0 = p->num_ref_idx_l0_default_active_minus1;
    *l1 = p->num_ref_idx_l1_default_active_minus1;
    *weighted = p->weighted_pred_flag;
    *bipred = p->weighted_bipred_idc;
    return true;
}

bool ff_avcs_map_fields(uint64_t pic, uint64_t seq, uint64_t *groups, uint64_t *type,
                        uint64_t *rate, uint64_t *width, uint64_t *height)
{
    const H264RawPPS *p = (const H264RawPPS *)(uintptr_t)pic;
    const H264RawSPS *s = (const H264RawSPS *)(uintptr_t)seq;
    *groups = p->num_slice_groups_minus1;
    *type = p->slice_group_map_type;
    *rate = p->slice_group_change_rate_minus1;
    *width = s->pic_width_in_mbs_minus1;
    *height = s->pic_height_in_map_units_minus1;
    return true;
}

bool ff_avcs_bit_position(uint64_t h, uint64_t *pos)
{
    FFViveCBSSyntax *s = &avc_slice_job(h)->io;
    *pos = s->gb ? get_bits_count(s->gb) : put_bits_count(s->pb);
    return true;
}

bool ff_avcs_alignment_one(uint64_t h)
{
    int64_t value = 1;
    return ffv_cbs_syntax_field(&avc_slice_job(h)->io, FFV_CBS_U, 1, "cabac_alignment_one_bit",
                                NULL, 1, 1, &value);
}
#endif
