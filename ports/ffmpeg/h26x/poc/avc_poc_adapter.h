/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_H264_POC_LOCAL
#include VIVE_H264_POC_LOCAL
#else
#include <vive_h264_poc.h>
#endif

static inline int ff_vive_h264_poc(int fields[2], int *picture, const SPS *s,
                                   H264POCContext *p, int structure, int ref)
{
    uint64_t offset, previous, high, result, valid;
    if (!vive_h264_poc((const uint8_t *)s->offset_for_ref_frame,
                       s->poc_cycle_length * sizeof(s->offset_for_ref_frame[0]),
                       (uint8_t *)fields, 2 * sizeof(*fields), HAVE_BIGENDIAN,
                       s->poc_type, s->log2_max_frame_num, s->log2_max_poc_lsb, structure, ref,
                       p->frame_num, p->prev_frame_num, p->prev_frame_num_offset,
                       p->poc_lsb, p->prev_poc_lsb, p->prev_poc_msb, p->poc_msb,
                       p->delta_poc[0], p->delta_poc[1], p->delta_poc_bottom,
                       s->offset_for_non_ref_pic, s->offset_for_top_to_bottom_field,
                       &offset, &previous, &high, &result, &valid))
        return AVERROR_INVALIDDATA;
    p->frame_num_offset = offset;
    p->prev_poc_lsb = previous;
    p->poc_msb = high;
    if (!valid)
        return AVERROR_INVALIDDATA;
    *picture = (int32_t)result;
    return 0;
}

static inline int ff_vive_h264_profile(const SPS *s)
{
    uint64_t profile;
    vive_h264_profile(s->profile_idc, s->constraint_set_flags, &profile);
    return profile;
}
