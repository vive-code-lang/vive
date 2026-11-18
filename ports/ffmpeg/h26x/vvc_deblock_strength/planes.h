/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/cpu.h"
#include "libavutil/frame.h"

__typeof__(ff_vvc_dsp_init) stock_ff_vvc_dsp_init;
__typeof__(ff_vvc_deblock_vertical) stock_ff_vvc_deblock_vertical;
__typeof__(ff_vvc_deblock_horizontal) stock_ff_vvc_deblock_horizontal;

enum { BORDER = 16, PITCH = PIXELS + 2 * BORDER, PLANE_BYTES = PITCH * PITCH * 2 };
static _Alignas(64) uint8_t initial_planes[3][PLANE_BYTES], image[2][3][PLANE_BYTES];
static VVCDSPContext filters[2][3];
static AVFrame plane_frame;
static int8_t qp[3][CELLS];
static DBParams db[16];

static void init_pixels(void)
{
    av_force_cpu_flags(0);
    for (int d = 0; d < 3; d++) {
        stock_ff_vvc_dsp_init(&filters[0][d], 8 + 2*d);
        ff_vvc_dsp_init(&filters[1][d], 8 + 2*d);
    }
    fc.frame = &plane_frame; fc.tab.deblock = db;
    for (int c = 0; c < 3; c++) fc.tab.qp[c] = qp[c];
    fc.tab.tb_height[CHROMA] = sizes[0]; fc.tab.tb_width[CHROMA] = sizes[1];
}

static void pixel_context(int n, int rs)
{
    int depth = 8 + 2 * (n % 3), unit = depth == 8 ? 1 : 2;
    sps.bit_depth = depth; sps.pixel_shift = unit - 1;
    sps.hshift[2] = sps.hshift[1]; sps.vshift[2] = sps.vshift[1];
    raw_sps.sps_chroma_format_idc = sps.vshift[1] ? 1 : sps.hshift[1] ? 2 : 3;
    raw_sps.sps_palette_enabled_flag = !!(n & 2);
    raw_sps.sps_ladf_enabled_flag = !!(n & 4);
    raw_sps.sps_ladf_lowest_interval_qp_offset = -2;
    raw_sps.sps_ladf_qp_offset[0] = 3; sps.num_ladf_intervals = 2;
    sps.ladf_interval_lower_bound[1] = (unsigned)(80 << (depth - 8));
    sps.qp_bd_offset = 6 * (depth-8);
    memset(initial_planes, 0xa7, sizeof(initial_planes));
    for (int c = 0; c < 3; c++) {
        db[rs].tc_offset[c] = (n + c) % 11 - 5;
        db[rs].beta_offset[c] = (n + 3*c) % 15 - 7;
        for (int i = 0; i < CELLS; i++) qp[c][i] = 27 + (n+i*7+c*3) % 24 + (c ? sps.qp_bd_offset : 0);
        int w = PIXELS >> sps.hshift[c], h = PIXELS >> sps.vshift[c];
        for (int y = 0; y < h; y++) for (int x = 0; x < w; x++) {
            int value = (64 + (n+c*17) % 73 + (x/4)%7 + (y/4)%5 + (x%2) + 2*(y%2)) << (depth-8);
            int index = (y+BORDER)*PITCH + x+BORDER;
            if (unit == 1) initial_planes[c][index] = value;
            else AV_WN16(initial_planes[c] + 2*index, value);
        }
    }
}

static int pixels(int n, int rx, int ry, int rs, uint64_t *changed)
{
    pixel_context(n, rs);
    const int unit = 1 << sps.pixel_shift;
    const int x = rx << sps.ctb_log2_size_y, y = ry << sps.ctb_log2_size_y;
    for (int v = 0; v < 2; v++) {
        Maps *maps = v ? &checked : &original;
        /* Untouched map entries are zero in a fresh frame. */
        for (size_t i = 0; i < sizeof(*maps); i++)
            if (((uint8_t *)maps)[i] == 0xa5) ((uint8_t *)maps)[i] = 0;
        bind_maps(maps);
        memcpy(image[v], initial_planes, sizeof(image[v]));
        for (int c = 0; c < 3; c++) {
            plane_frame.data[c] = image[v][c] + (BORDER*PITCH+BORDER)*unit;
            plane_frame.linesize[c] = PITCH * unit;
        }
        fc.vvcdsp = filters[v][n % 3];
        (v ? ff_vvc_deblock_vertical : stock_ff_vvc_deblock_vertical)(&lc,x,y,rs);
        (v ? ff_vvc_deblock_horizontal : stock_ff_vvc_deblock_horizontal)(&lc,x,y,rs);
    }
    for (int c = 0; c < 3; c++)
        for (size_t i = 0; i < PLANE_BYTES; i++) {
            if (image[0][c][i] != image[1][c][i]) {
                fprintf(stderr, "case %d plane %d byte %zu: stock %d checked %d\n", n,c,i,image[0][c][i],image[1][c][i]);
                return 1;
            }
            *changed += initial_planes[c][i] != image[0][c][i];
        }
    return 0;
}
