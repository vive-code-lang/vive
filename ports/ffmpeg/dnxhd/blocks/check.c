/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavutil/cpu.h"
#include "libavcodec/dnxhdenc.c"

static DNXHDEncContext s;
static AVCodecContext context;
static CIDEntry cid;
static _Alignas(64) uint8_t plane[3][1120 * 640];

int main(void)
{
    const int widths[] = { 256, 271, 257 }, heights[] = { 144, 135, 1080 };
    for (unsigned p = 0; p < 3; p++)
        for (size_t i = 0; i < sizeof(plane[p]); i++)
            plane[p][i] = (i * 161U) ^ (i >> 5) ^ (p * 53);
    s.thread[0] = &s;
    s.m.c.avctx = &context;
    s.cid_table = &cid;
    for (int cpu = 0; cpu < 2; cpu++) {
        av_force_cpu_flags(cpu ? -1 : 0);
        for (int format = 0; format < 3; format++) {
            int wide = format > 0, full = format == 2;
            s.bit_depth = cid.bit_depth = wide ? 10 : 8;
            s.block_width_l2 = 3 + wide;
            s.is_444 = full;
            ff_pixblockdsp_init(&s.m.pdsp, s.bit_depth);
            ff_blockdsp_init(&s.m.c.bdsp);
            s.get_pixels_8x4_sym = wide ? dnxhd_10bit_get_pixels_8x4_sym : dnxhd_8bit_get_pixels_8x4_sym;
            ff_dnxhdenc_init(&s);
            for (int dim = 0; dim < 3; dim++) {
                context.width = widths[dim]; context.height = heights[dim];
                for (int inter = 0; inter < 2; inter++)
                    for (int reverse = 0; reverse < 2; reverse++)
                        for (int edge = 0; edge < 2; edge++) {
                            s.interlaced = inter;
                            s.m.c.mb_height = ((context.height + 15) / 16 + inter) / (1 + inter);
                            ff_videodsp_init(&s.m.c.vdsp, s.bit_depth);
                            if (!edge)
                                s.m.c.vdsp.emulated_edge_mc = NULL;
                            for (int p = 0; p < 3; p++) {
                                int cols = p && !full ? (context.width + 1) / 2 : context.width;
                                int stride = FFALIGN((cols + 16) * (1 + wide), 64);
                                s.src[p] = plane[p] + (reverse ? (1100 * stride) : 0);
                                int pitch = (reverse ? -stride : stride) * (1 + inter);
                                if (!p) {
                                    s.m.c.linesize = pitch;
                                    s.dct_y_offset = 8 * pitch;
                                } else {
                                    s.m.c.uvlinesize = pitch;
                                    s.dct_uv_offset = 8 * pitch;
                                }
                            }
                            const int x[] = { 0, (context.width - 1) / 16, 0, (context.width - 1) / 16 };
                            const int y[] = { 0, 0, s.m.c.mb_height - 1, s.m.c.mb_height - 1 };
                            for (int pos = 0; pos < 4; pos++) {
                                memset(s.blocks, 0xc5, sizeof(s.blocks));
                                memset(s.edge_buf_y, 0x5a, sizeof(s.edge_buf_y));
                                memset(s.edge_buf_uv, 0x5a, sizeof(s.edge_buf_uv));
                                dnxhd_get_blocks(&s, x[pos], y[pos]);
                                uint8_t component[12] = {0};
                                for (int i = 0; i < 8 + 4 * full; i++)
                                    component[i] = dnxhd_switch_matrix(&s, i);
                                fwrite(component, sizeof(component), 1, stdout);
                                fwrite(s.blocks, sizeof(s.blocks), 1, stdout);
                                fwrite(s.edge_buf_y, sizeof(s.edge_buf_y), 1, stdout);
                                fwrite(s.edge_buf_uv, sizeof(s.edge_buf_uv), 1, stdout);
                            }
                        }
            }
        }
    }
    return ferror(stdout);
}
