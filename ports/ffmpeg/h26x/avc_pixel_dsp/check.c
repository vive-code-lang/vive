/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavcodec/h264dsp.h"
#include "libavutil/cpu.h"
#include "avc_pixel_dsp_adapter.h"
#include <stdio.h>
#include <string.h>

enum { W = 40, H = 36 };
typedef union Plane {
    uint16_t words[W * H];
    uint8_t bytes[2 * W * H];
} Plane;

static void filter(const H264DSPContext *dsp, int shape, int intra, uint8_t *q, ptrdiff_t stride,
                   int alpha, int beta, int8_t *tc)
{
#define EDGE(slot, field) case slot: if (intra) dsp->field##_intra(q,stride,alpha,beta); \
                                      else dsp->field(q,stride,alpha,beta,tc); break
    switch (shape) {
        EDGE(0, v_loop_filter_luma);
        EDGE(1, h_loop_filter_luma);
        EDGE(2, h_loop_filter_luma_mbaff);
        EDGE(3, v_loop_filter_chroma);
        EDGE(4, h_loop_filter_chroma);
        EDGE(5, h_loop_filter_chroma_mbaff);
    }
#undef EDGE
}

/* Center each edge on both sides of the three admission tests, the stronger
 * intra threshold and the independent outer-pixel thresholds. Neighboring
 * segments use different inputs so skip and MBAFF steps are observable. */
static void paint(Plane *p, int depth, int origin, int across, int along,
                  int style, int alpha, int beta)
{
    unsigned scale = 1u << (depth - 8), maximum = (1u << depth) - 1;
    memset(p, 0x7b, sizeof(*p));
    for (int j = 0; j < 16; j++) {
        int base = ((j * 13) % 81 + 50) * scale;
        int a = alpha * scale, b = beta * scale;
        int side[8] = { -10, 2, -3, 0, 7, 8, 9, 11 };
        for (int i = 0; i < 8; i++) side[i] *= scale;
        switch (style) {
        case 1: case 2: case 3: side[4] = a + style - 2; side[5] = side[4]; break;
        case 4: case 5: case 6: side[2] = b + style - 5; break;
        case 7: case 8: case 9: side[5] = side[4] - b + style - 8; break;
        case 10: case 11: case 12: side[4] = (a >> 2) + 2 + style - 11; break;
        case 13: side[1] = side[3] - b; break;
        case 14: side[6] = side[4] + b; break;
        case 15: base = 0; side[0] = side[3] = side[4] = 0; side[5] = b/2; break;
        case 16: base = maximum; side[0] = side[3] = side[4] = 0; side[5] = -b/2; break;
        case 17:
            for (int i = 0; i < 8; i++)
                side[i] = (int)((i * 379u + 811u * j + 1u) % (scale * 23 + 1)) - (int)scale * 11;
            break;
        }
        for (int i = 0; i < 8; i++) {
            int pos = origin + j * along + (i - 4) * across;
            int v = av_clip(base + side[i], 0, maximum);
            if (depth == 8) p->bytes[pos] = v;
            else p->words[pos] = v;
        }
    }
}

static void swap16(Plane *p)
{
    for (size_t i = 0; i < FF_ARRAY_ELEMS(p->words); i++)
        p->words[i] = av_bswap16(p->words[i]);
}

int main(void)
{
    const int depths[] = {8, 9, 10, 12, 14};
    const int thresholds[][2] = {{0, 18}, {100, 0}, {4, 2}, {16, 8}, {51, 18}, {255, 18}};
    int8_t limits[][4] = {{-1, 0, 1, 2}, {3, 5, -1, 0}, {0, 0, 0, 0}, {25, 1, 127, -1}};
    unsigned cases = 0, opposite_byte_order = 0, changed[2][6] = {{0}};
    av_force_cpu_flags(0);
    for (size_t di = 0; di < FF_ARRAY_ELEMS(depths); di++) {
        int depth = depths[di], unit = 1 + (depth > 8);
        for (int chroma = 0; chroma <= 3; chroma++) {
            H264DSPContext stock = {0}, checked = {0};
            ff_h264dsp_init(&stock, depth, chroma);
            avc_pixel_dsp_init(&checked, depth, chroma);
            for (int shape = 0; shape < 6; shape++)
            for (int sign = -1; sign <= 1; sign += 2)
            for (size_t t = 0; t < FF_ARRAY_ELEMS(thresholds); t++)
            for (int style = 0; style < 18; style++) {
                int vertical = shape == 0 || shape == 3;
                int across = vertical ? sign * W : 1, along = vertical ? 1 : sign * W;
                int origin = (sign > 0 ? 8 : 24) * W + 8;
                int alpha = thresholds[t][0], beta = thresholds[t][1];
                int stride = sign * W * unit + (unit == 2 && style == 16);
                Plane initial, a, b;
                paint(&initial, depth, origin, across, along, style, alpha, beta);
                for (int intra = 0; intra <= 1; intra++) {
                    int vectors = intra ? 1 : FF_ARRAY_ELEMS(limits);
                    for (int k = 0; k < vectors; k++) {
                        a = b = initial;
                        filter(&stock, shape, intra, &a.bytes[origin*unit], stride,
                               alpha, beta, limits[k]);
                        filter(&checked, shape, intra, &b.bytes[origin*unit], stride,
                               alpha, beta, limits[k]);
                        if (memcmp(&a, &b, sizeof(a))) {
                            size_t i = 0;
                            while (a.bytes[i] == b.bytes[i]) i++;
                            fprintf(stderr, "depth=%d chroma=%d shape=%d sign=%d alpha=%d beta=%d "
                                            "style=%d intra=%d tc=%d byte=%zu stock=%u surface=%u\n",
                                    depth,chroma,shape,sign,alpha,beta,style,intra,k,i,a.bytes[i],b.bytes[i]);
                            return 1;
                        }
                        if (unit == 2 && style == 17 && chroma == 2) {
                            const int lanes[] = {4, 4, 2, 2, 4, 2};
                            b = initial;
                            swap16(&b);
                            if (!vive_avc_deblock_edge(b.bytes, sizeof(b), origin*unit, across*unit,
                                                      along*unit, depth, !HAVE_BIGENDIAN, alpha, beta,
                                                      AV_RL32(limits[k]), lanes[shape], shape < 3, intra))
                                return 3;
                            swap16(&b);
                            if (memcmp(&a, &b, sizeof(a))) return 4;
                            opposite_byte_order++;
                        }
                        changed[intra][shape] += !!memcmp(&a, &initial, sizeof(a));
                        cases++;
                    }
                }
            }
        }
    }
    for (int intra = 0; intra <= 1; intra++)
        for (int shape = 0; shape < 6; shape++)
            if (!changed[intra][shape]) return 2;
    printf("%u complete-plane comparisons across 12 callbacks, 5 depths and 4 chroma formats; "
           "%u additional opposite-byte-order cases\n", cases, opposite_byte_order);
    return 0;
}
