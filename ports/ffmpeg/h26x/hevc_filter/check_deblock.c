/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavcodec/hevc/dsp.h"
#include "hevc_filter.h"
#include "deblock_adapter.h"

enum { W = 27, H = 23 };
typedef union { uint8_t bytes[2 * W * H]; uint16_t words[W * H]; } Plane;
static uint32_t seed = 0x2347afe2;

static void fill(Plane *plane, int depth, int horizontal, int style)
{
    const int scale = 1 << (depth - 8);
    memset(plane, 0xa5, sizeof(*plane));
    for (int y = 0; y < H; y++)
        for (int x = 0; x < W; x++) {
            int perp = (horizontal ? y : x) - 10, along = horizontal ? x : y;
            int step = perp >= 0;
            seed = seed * 1664525u + 1013904223u;
            int noise = seed >> 24;
            int levels[] = {60 + 6 * step, 40 + 12 * step + 2 * perp,
                            128 + 6 * step + (noise & 7), (perp & 1) ? 249 : 5,
                            1 + 3 * step + (along & 3), 254 - 3 * step - (along & 3),
                            124 + 7 * step + ((perp == -3 || perp == 2) && (along & 4) ? 25 : 0),
                            100 + 2 * step + (perp >= 2 ? 3 : 0), noise};
            int v = levels[style] * scale + (style == 2 ? noise % scale : 0);
            if (depth == 8)
                plane->bytes[y * W + x] = v;
            else
                plane->words[y * W + x] = v;
        }
}

static void filter(HEVCDSPContext *dsp, uint8_t *q, ptrdiff_t stride, int luma, int horizontal,
                   int beta, int tc[2], uint8_t p[2], uint8_t s[2])
{
    if (luma)
        (horizontal ? dsp->hevc_h_loop_filter_luma : dsp->hevc_v_loop_filter_luma)(q, stride, beta, tc, p, s);
    else
        (horizontal ? dsp->hevc_h_loop_filter_chroma : dsp->hevc_v_loop_filter_chroma)(q, stride, tc, p, s);
}

int main(void)
{
    static const int depths[] = {8, 9, 10, 12};
    static const int thresholds[][3] = {{16, 0, 4}, {48, 6, 0}, {64, 8, 4}, {8, 1, 2}, {32, 3, 7}};
    unsigned cases = 0, changed[2] = {0};
    av_force_cpu_flags(0);
    for (unsigned d = 0; d < 4; d++) {
        const int depth = depths[d], bytes = 1 + (depth > 8);
        HEVCDSPContext stock = {0}, surface = {0};
        ff_hevc_dsp_init(&stock, depth);
        ff_vive_hevc_deblock_init(&surface, depth);
        for (int luma = 0; luma <= 1; luma++)
        for (int h = 0; h <= 1; h++)
        for (int sign = -1; sign <= 1; sign += 2)
        for (int style = 0; style < 9; style++)
        for (unsigned t = 0; t < sizeof(thresholds) / sizeof(*thresholds); t++)
        for (int mask = 0; mask < 16; mask++) {
            Plane initial, a, b;
            int beta = thresholds[t][0], tc[] = { thresholds[t][1], thresholds[t][2] };
            uint8_t p[] = { mask & 1, mask & 2 }, s[] = { mask & 4, mask & 8 };
            ptrdiff_t stride = sign * W * bytes;
            int center = (10 * W + 10) * bytes;
            fill(&initial, depth, h, style);
            a = b = initial;
            filter(&stock, a.bytes + center, stride, luma, h, beta, tc, p, s);
            filter(&surface, b.bytes + center, stride, luma, h, beta, tc, p, s);
            if (memcmp(&a, &b, sizeof(a))) {
                for (size_t i = 0; i < sizeof(a); i++)
                    if (a.bytes[i] != b.bytes[i]) {
                        fprintf(stderr, "depth=%d luma=%d horizontal=%d stride=%td style=%d mask=%d beta=%d tc=(%d,%d) byte=%zu stock=%u Surface=%u\n",
                                depth, luma, h, stride, style, mask, beta, tc[0], tc[1],
                                i, a.bytes[i], b.bytes[i]);
                        return 1;
                    }
            }
            changed[luma] += memcmp(&a, &initial, sizeof(a)) != 0;
            cases++;
        }
    }
    printf("%u stock deblock comparisons, %u changed chroma planes, %u changed luma planes\n",
           cases, changed[0], changed[1]);
    return 0;
}
