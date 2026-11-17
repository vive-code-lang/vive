/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_vps_writer.h>
#include "libavutil/internal.h"

_Static_assert(sizeof(PTLCommon) == 51 && offsetof(PTLCommon, level_idc) == 50 &&
               offsetof(PTL, sub_layer_ptl) == sizeof(PTLCommon), "HEVC profile record layout");

bool ff_vive_vps_writer_short_word(void)
{
    av_log(NULL, AV_LOG_ERROR, "Internal error, put_bits buffer too small\n");
    av_assert2(0);
    return true;
}

int ff_hevc_encode_nal_vps(HEVCVPS *v, unsigned int id, uint8_t *buf, int size)
{
    uint64_t status, written;
    PTL *ptl = &v->ptl;
    if (!vive_hevc_write_vps(id, v->vps_max_layers, v->vps_max_sub_layers,
                             v->vps_temporal_id_nesting_flag, v->vps_sub_layer_ordering_info_present_flag,
                             v->vps_max_layer_id, v->vps_num_layer_sets, v->vps_timing_info_present_flag,
                             v->vps_num_units_in_tick, v->vps_time_scale, v->vps_poc_proportional_to_timing_flag,
                             v->vps_num_ticks_poc_diff_one, v->vps_num_hrd_parameters, BUF_BITS, HAVE_BIGENDIAN,
                             (const uint8_t *)ptl, offsetof(PTL, sub_layer_profile_present_flag),
                             ptl->sub_layer_profile_present_flag, sizeof(ptl->sub_layer_profile_present_flag),
                             ptl->sub_layer_level_present_flag, sizeof(ptl->sub_layer_level_present_flag),
                             (const uint8_t *)v->vps_max_dec_pic_buffering, sizeof(v->vps_max_dec_pic_buffering),
                             (const uint8_t *)v->vps_num_reorder_pics, sizeof(v->vps_num_reorder_pics),
                             (const uint8_t *)v->vps_max_latency_increase, sizeof(v->vps_max_latency_increase),
                             buf, FFMAX(size, 0), &status, &written))
        return AVERROR_INVALIDDATA;
    if (status == 0)
        return written;
    if (status == 3)
        av_assert0((int)written < size);
    avpriv_report_missing_feature(NULL, "%s",
                                  status == 1 ? "Writing layer_id_included_flag" : "Writing HRD parameters");
    return AVERROR_PATCHWELCOME;
}
