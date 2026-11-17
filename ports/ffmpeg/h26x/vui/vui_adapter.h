/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_h26x_vui.h>
#include <h26x_bit_context.h>
#include "libavutil/intreadwrite.h"

void ff_h2645_decode_common_vui_params(GetBitContext *gb, H2645VUI *vui, void *logctx)
{
    uint8_t values[17 * 4];
    FFViveH26xBits input = ff_vive_h26x_bits(gb);
    uint64_t next, fields, unknown_sar;

    av_log(logctx, AV_LOG_DEBUG, "Decoding VUI\n");
    if (!vive_h26x_vui(input.data, input.bytes, values, sizeof(values), input.pos, input.limit,
                       &next, &fields, &unknown_sar))
        return;
    ff_vive_h26x_at(gb, next);
    if (unknown_sar)
        av_log(logctx, AV_LOG_WARNING, "Unknown SAR index: %u.\n", (unsigned)unknown_sar);

    #define FIELD(index, member) \
        do { if (fields & (UINT64_C(1) << (index))) \
            vui->member = AV_RL32(values + 4 * (index)); } while (0)
    FIELD(0, sar.num);
    FIELD(1, sar.den);
    FIELD(2, aspect_ratio_idc);
    FIELD(3, aspect_ratio_info_present_flag);
    FIELD(4, overscan_info_present_flag);
    FIELD(5, overscan_appropriate_flag);
    FIELD(6, video_signal_type_present_flag);
    FIELD(7, video_format);
    FIELD(8, video_full_range_flag);
    FIELD(9, colour_description_present_flag);
    FIELD(10, colour_primaries);
    FIELD(11, transfer_characteristics);
    FIELD(12, matrix_coeffs);
    FIELD(13, chroma_loc_info_present_flag);
    FIELD(14, chroma_sample_loc_type_top_field);
    FIELD(15, chroma_sample_loc_type_bottom_field);
    FIELD(16, chroma_location);
    #undef FIELD
}
