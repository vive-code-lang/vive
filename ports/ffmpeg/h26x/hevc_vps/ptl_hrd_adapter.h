/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_vps.h>
#include <h26x_bit_context.h>

bool ff_vive_vps_log_profile(uint64_t context, uint64_t profile)
{
#if !CONFIG_SMALL
    const char *name = avcodec_profile_name(AV_CODEC_ID_HEVC, profile);
    av_log((void *)(uintptr_t)context, name ? AV_LOG_DEBUG : AV_LOG_WARNING,
           "%s profile bitstream\n", name ? name : "Unknown");
#endif
    return true;
}

/* Each view starts at a pinned FFmpeg field. The Surface parser writes the
 * caller's existing bytes, including partial parse results on an error. */
_Static_assert(sizeof(PTLCommon) == 51 && offsetof(PTLCommon, level_idc) == 50 &&
               offsetof(PTL, sub_layer_ptl) == sizeof(PTLCommon), "HEVC profile record layout");
_Static_assert(offsetof(HEVCHdrParams, cpb_cnt_minus1) == 16 &&
               sizeof(HEVCSublayerHdrParams) == 516, "HEVC HRD record layout");

static int parse_ptl(GetBitContext *gb, AVCodecContext *avctx, int present,
                     PTL *ptl, int max_num_sub_layers)
{
    FFViveH26xBits b = ff_vive_h26x_bits(gb);
    uint64_t next, error, detail;
    if (!vive_hevc_ptl(b.data, b.bytes, b.pos, b.end, b.limit, (uintptr_t)avctx, present, max_num_sub_layers,
                       (uint8_t *)ptl, offsetof(PTL, sub_layer_profile_present_flag),
                       ptl->sub_layer_profile_present_flag, sizeof(ptl->sub_layer_profile_present_flag),
                       ptl->sub_layer_level_present_flag, sizeof(ptl->sub_layer_level_present_flag),
                       &next, &error, &detail))
        return -1;
    ff_vive_h26x_at(gb, next);
    switch (error) {
    case 0: return 0;
    case 1: av_log(avctx, AV_LOG_ERROR, "PTL information too short\n"); break;
    case 2: av_log(avctx, AV_LOG_ERROR, "PTL information for sublayer %i too short\n", (int)detail); break;
    case 3: av_log(avctx, AV_LOG_ERROR, "Not enough data for sublayer %i level_idc\n", (int)detail); break;
    }
    return -1;
}

static int decode_hrd(GetBitContext *gb, int common, HEVCHdrParams *hdr, int layers)
{
    FFViveH26xBits b = ff_vive_h26x_bits(gb);
    uint64_t next, error, detail;
    if (!vive_hevc_hrd(b.data, b.bytes, b.pos, b.limit, common, layers, HAVE_BIGENDIAN,
                       (uint8_t *)hdr, offsetof(HEVCHdrParams, cpb_cnt_minus1),
                       hdr->cpb_cnt_minus1, sizeof(hdr->cpb_cnt_minus1),
                       (uint8_t *)hdr->elemental_duration_in_tc_minus1, sizeof(hdr->elemental_duration_in_tc_minus1),
                       (uint8_t *)hdr->nal_params, sizeof(hdr->nal_params),
                       (uint8_t *)hdr->vcl_params, sizeof(hdr->vcl_params), &next, &error, &detail))
        return AVERROR_INVALIDDATA;
    ff_vive_h26x_at(gb, next);
    if (error) {
        av_log(NULL, AV_LOG_ERROR, "nb_cpb %d invalid\n", (int)detail);
        return AVERROR_INVALIDDATA;
    }
    return 0;
}
