/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#ifdef VIVE_TEST_GRAY
#undef CONFIG_GRAY
#define CONFIG_GRAY 1
#endif
#include "libavcodec/h264_slice.c"
#define backup_mb_border checked_backup
#define loop_filter checked_loop_filter
#include "avc_filter_slice_adapter.h"
#undef backup_mb_border
#undef loop_filter
#include <stdio.h>

int main(void)
{
    static H264Context h;
    static H264SliceContext sl;
    static SPS sps;
    static _Alignas(32) uint8_t planes[3][4096];
    static _Alignas(32) uint8_t saved[2][2][3][96];
    uint32_t rng = 17;
    h.ps.sps = &sps;
    sl.mb_x = 1;
    for (size_t i = 0; i < sizeof(planes); i++) {
        rng = rng * 1664525 + 1013904223;
        ((uint8_t *)planes)[i] = rng >> 24;
    }
    unsigned cases = 0;
    for (int i = 0; i < 256; i++) {
        sl.mb_y = i & 1;
        sl.mb_mbaff = !!(i & 2);
        h.mb_aff_frame = !!(i & 4);
        h.pixel_shift = !!(i & 8);
        sps.chroma_format_idc = (i >> 4) & 3;
        h.flags = i & 64 ? AV_CODEC_FLAG_GRAY : 0;
        int simple = !!(i & 128);
        for (int sign = -1; sign <= 1; sign += 2) {
            memset(saved, 0xa5, sizeof(saved));
            int off = sign > 0 ? 128 : 3584;
            const uint8_t *y = planes[0] + off, *cb = planes[1] + off, *cr = planes[2] + off;
            for (int k = 0; k < 2; k++) {
                sl.top_borders[0] = saved[k][0];
                sl.top_borders[1] = saved[k][1];
                if (k) checked_backup(&h, &sl, y, cb, cr, 96*sign, 64*sign, simple);
                else backup_mb_border(&h, &sl, y, cb, cr, 96*sign, 64*sign, simple);
            }
            if (memcmp(saved[0], saved[1], sizeof(saved[0]))) {
                fprintf(stderr, "border mismatch in case %d stride sign %d\n", i, sign);
                return 1;
            }
            cases++;
        }
    }
    printf("%u complete H.264 border banks match; CONFIG_GRAY=%d\n", cases, CONFIG_GRAY);
}
