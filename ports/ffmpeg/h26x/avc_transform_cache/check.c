/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavutil/internal.h"
#include <libavcodec/h264_cavlc.c>
#include "avc_transform_cache_adapter.h"
#include <stdio.h>

int main(void)
{
    static H264Context h;
    static H264SliceContext sl;
    static SPS sps;
    uint8_t before[3][48], after[3][48];
    h.ps.sps = &sps;
    sl.mb_xy = 1;
    for (int shift = 0; shift < 3; shift++) {
        h.chroma_y_shift = shift;
        for (unsigned i = 0; i < sizeof(sl.non_zero_count_cache); i++)
            sl.non_zero_count_cache[i] = i*37 + 3;
        memset(before, 0xa6, sizeof(before));
        memcpy(after, before, sizeof(after));
        h.non_zero_count = before;
        write_back_non_zero_count(&h, &sl);
        h.non_zero_count = after;
        ff_vive_record_coefficients(&h, &sl);
        if (memcmp(before, after, sizeof(before))) return 1;
    }
    unsigned count = 0;
    for (int mode = 0; mode < 2; mode++) {
        sps.direct_8x8_inference_flag = mode;
        for (int code = 0; code < 13*13*13*13; code++) {
            int digits = code;
            for (int part = 0; part < 4; part++, digits /= 13)
                sl.sub_mb_type[part] = ff_h264_b_sub_mb_type_info[digits % 13].type;
            if (get_dct8x8_allowed(&h, &sl) != ff_vive_sub_transform(&h, &sl))
                return 2;
            ++count;
        }
    }
    printf("AVC transform cache: all %u four-subpartition modes and three coefficient layouts matched\n", count);
    return 0;
}
