/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define ff_h264_filter_mb     ff_original_mb
#define ff_h264_filter_mb_fast ff_original_mb_fast
#include "libavcodec/h264_loopfilter.c"
#include "vive_avc_deblock.h"
#include <stdio.h>

int main(void)
{
    int16_t strengths[8] = {0};
    unsigned checked = 0;
    for (int a = 0; a < 156; ++a) {
        for (int pattern = 0; pattern <= 256; ++pattern) {
            int b = (a * 29 + pattern) % 156;
            int qp = a % 52;
            for (int step = 1; step <= 2; ++step) {
                for (int chroma = 0; chroma < 2; ++chroma) {
                    unsigned tc = 0;
                    for (int i = 0; i < 4; ++i) {
                        int strength = pattern == 256 ? 4 : (pattern >> (2*i)) & 3;
                        strengths[i*step] = strength;
                        if (strength < 4)
                            tc |= (unsigned)(uint8_t)(tc0_table[a][strength] + chroma) << (8*i);
                    }
                    int strong = pattern == 256;
                    unsigned expected = !alpha_table[a] || !beta_table[b] ? 0 : strong ? 2 : 1;
                    uint64_t mode, alpha, beta, clips;
                    if (!vive_avc_edge_thresholds((uint8_t *)strengths, (3*step+1)*sizeof(int16_t),
                              HAVE_BIGENDIAN, step, qp, a-qp, b-qp, chroma, strong,
                              &mode,&alpha,&beta,&clips) ||
                        mode != expected || alpha != alpha_table[a] || beta != beta_table[b] ||
                        clips != (expected == 1 ? tc : 0)) {
                        fprintf(stderr, "QP indices %d/%d strength pattern %d step %d chroma %d\n",
                                a, b, pattern, step, chroma);
                        return 1;
                    }
                    checked++;
                }
            }
        }
    }
    printf("%u H.264 edge threshold and clip decisions match FFmpeg tables\n", checked);
}
