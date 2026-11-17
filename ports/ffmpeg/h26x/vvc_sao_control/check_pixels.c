/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#define get_virtual_boundary stock_boundary
#define ff_vvc_sao_copy_ctb_to_hv stock_save_ctu
#define ff_vvc_sao_filter stock_filter_ctu
#define copy_ctb stock_copy_ctb
#define copy_pixel stock_pixel
#define copy_vert stock_column
#define copy_ctb_to_hv stock_cache
#define sao_extends_edges stock_extend
#define sao_restore_vb stock_vb
#include "libavcodec/vvc/filter.c"
#undef copy_ctb
#undef copy_pixel
#undef copy_vert
#undef copy_ctb_to_hv
#undef sao_extends_edges
#undef sao_restore_vb
#undef get_virtual_boundary
#undef ff_vvc_sao_copy_ctb_to_hv
#undef ff_vvc_sao_filter
#include "libavutil/cpu.h"
void ff_vvc_sao_filter(VVCLocalContext *, int, int);
void ff_vvc_sao_copy_ctb_to_hv(VVCLocalContext *, int, int, int);
#include "vvc_sao_boundary.h"
#include "vvc_sao_control_adapter.h"

enum { W = 112, H = 80, BLOCK = 32, NX = 4, NY = 3, PITCH = 128, CACHE = 2048, SCRATCH = (BLOCK + 2) * PITCH };
static uint8_t src[SCRATCH], dest[2][SCRATCH], hor[2][CACHE], vert[2][CACHE];

static void pattern(uint8_t *dst, size_t size, unsigned phase)
{
    for (size_t i = 0; i < size; i++) dst[i] = (i * (phase + 97) ^ (i >> 4) ^ phase) & 255;
}

static int controllers(void)
{
    enum { STRIDE = 2 * W + 16 };
    static VVCLocalContext local[2];
    static VVCFrameContext frames[2];
    static AVFrame avframes[2];
    static SliceContext sc;
    static H266RawSliceHeader sh;
    static H266RawPPS rpps;
    static H266RawSPS rsps;
    static VVCPPS pps;
    static VVCSPS sps;
    static SAOParams params[NX * NY];
    static int16_t slices[NX * NY];
    static uint8_t planes[2][3][H * STRIDE], hcache[2][3][CACHE], vcache[2][3][CACHE];
    uint16_t col[] = {0,0,2,2}, row[] = {0,1,1};
    sps.r = &rsps; sps.ctb_size_y = BLOCK; sps.ctb_log2_size_y = 5;
    pps.r = &rpps; pps.ctb_width = NX; pps.ctb_height = NY; pps.width = W; pps.height = H;
    pps.ctb_to_col_bd = col; pps.ctb_to_row_bd = row;
    sc.sh.r = &sh;
    unsigned checks = 0, row_phases = 0;
    av_force_cpu_flags(0);
    for (int policy = 0; policy < 16; policy++)
    for (int format = 0; format < 12; format++) {
        int depth = (int[]){8,10,12}[format % 3], chroma = format / 3;
        int unit = 1 + (depth > 8), channels = chroma ? 3 : 1;
        int signed_pitch = (format ^ policy) & 1 ? -STRIDE : STRIDE;
        sps.pixel_shift = unit - 1;
        rsps.sps_chroma_format_idc = chroma;
        for (int c = 0; c < 3; c++) {
            sps.hshift[c] = c && (chroma == 1 || chroma == 2);
            sps.vshift[c] = c && chroma == 1;
        }
        rpps.pps_loop_filter_across_slices_enabled_flag = !(policy & 1);
        rpps.num_tiles_in_pic = policy & 2 ? 4 : 1;
        rpps.pps_loop_filter_across_tiles_enabled_flag = !(policy & 2);
        rsps.sps_num_subpics_minus1 = !!(policy & 4);
        for (int n = 0; n < 2; n++) {
            rsps.sps_loop_filter_across_subpic_enabled_flag[n] = !(policy & 4);
            rsps.sps_subpic_ctu_top_left_x[n] = n * 2;
            rsps.sps_subpic_ctu_top_left_y[n] = 0;
            rsps.sps_subpic_width_minus1[n] = 1;
            rsps.sps_subpic_height_minus1[n] = NY - 1;
        }
        rsps.sps_virtual_boundaries_enabled_flag = !!(policy & 8);
        for (int i = 0; i < NX * NY; i++) {
            slices[i] = (i + i / NX + format) % 3;
            for (int c = 0; c < 3; c++) {
                params[i].type_idx[c] = (i + c + format) % 4 < 2 ? 2 : (i + c) & 1;
                params[i].eo_class[c] = (i + c + policy) & 3;
                params[i].band_position[c] = (i * 7 + c) & 31;
                for (int j = 0; j < 5; j++)
                    params[i].offset_val[c][j] = (7 * j + i + c) % 15 - 7;
            }
        }
        for (int k = 0; k < 2; k++) {
            VVCFrameContext *fc = &frames[k];
            local[k].fc = fc; local[k].sc = &sc;
            fc->ps.sps = &sps; fc->ps.pps = &pps; fc->frame = &avframes[k];
            fc->ps.ph.num_ver_vbs = 3; fc->ps.ph.num_hor_vbs = 2;
            memcpy(fc->ps.ph.vb_pos_x, (uint16_t[]){8,32,72}, 3 * sizeof(uint16_t));
            memcpy(fc->ps.ph.vb_pos_y, (uint16_t[]){24,64}, 2 * sizeof(uint16_t));
            fc->tab.slice_idx = slices; fc->tab.sao = params;
            ff_vvc_dsp_init(&fc->vvcdsp, depth);
            pattern(local[k].sao_buffer, sizeof(local[k].sao_buffer), policy);
            for (int c = 0; c < 3; c++) {
                uint8_t *pixels = planes[k][c];
                pattern(pixels, sizeof(planes[k][c]), c + policy);
                if (unit == 2) {
                    for (unsigned j = 0; j < sizeof(planes[k][c]); j += 2) {
                        uint16_t v = (j * (c + 263) + j / 72 + policy) & ((1 << depth) - 1);
                        memcpy(pixels + j, &v, 2);
                    }
                }
                fc->frame->linesize[c] = signed_pitch;
                fc->frame->data[c] = pixels + (signed_pitch < 0 ? ((H >> sps.vshift[c]) - 1) * STRIDE : 0);
                fc->tab.sao_pixel_buffer_h[c] = hcache[k][c];
                fc->tab.sao_pixel_buffer_v[c] = vcache[k][c];
                memset(hcache[k][c], 0xa9, CACHE); memset(vcache[k][c], 0x95, CACHE);
            }
        }
        for (int y = 0; y < NY; y++)
        for (int x = 0; x < NX; x++) {
            stock_save_ctu(&local[0], x, y, y + 1 == NY);
            ff_vvc_sao_copy_ctb_to_hv(&local[1], x, y, y + 1 == NY);
            if (memcmp(hcache[0], hcache[1], sizeof(hcache[0])) ||
                memcmp(vcache[0], vcache[1], sizeof(vcache[0]))) return 1;
            row_phases++;
        }
        for (int i = 0; i < NX * NY; i++) {
            int idx = policy & 1 ? NX * NY - i - 1 : i;
            int x = idx % NX, y = idx / NX;
            sh.curr_subpic_idx = (policy & 4) && x >= 2;
            stock_filter_ctu(&local[0], x * BLOCK, y * BLOCK);
            ff_vvc_sao_filter(&local[1], x * BLOCK, y * BLOCK);
            if (memcmp(planes[0], planes[1], sizeof(planes[0])) ||
                memcmp(local[0].sao_buffer, local[1].sao_buffer, sizeof(local[0].sao_buffer))) {
                fprintf(stderr, "CTU %d,%d policy %d depth %d channels %d\n", x,y,policy,depth,channels);
                return 1;
            }
            checks++;
        }
    }
    printf("%u VVC CTU filter steps and %u retained-edge phases\n", checks, row_phases);
    return 0;
}

int main(void)
{
    static VVCFrameContext fc;
    static VVCPPS pps = {.width = W, .height = H, .ctb_width = NX, .ctb_height = NY};
    static VVCSPS sps;
    fc.ps.sps = &sps; fc.ps.pps = &pps;
    unsigned cache = 0, extension = 0, boundary = 0;
    pattern(src, sizeof(src), 13);
    for (int format = 0; format < 8; format++)
    for (int cy = 0; cy < NY; cy++)
    for (int cx = 0; cx < NX; cx++)
    for (int sign = 0; sign < 4; sign++) {
        int c = (cx + cy) % 3, shift = format & 1, hx = (format >> 1) & 1, vy = format >> 2;
        int unit = 1 << shift, x = cx * BLOCK, y = cy * BLOCK;
        int w = FFMIN(BLOCK, W - x) >> hx, h = FFMIN(BLOCK, H - y) >> vy;
        ptrdiff_t ss = (sign & 1) ? -PITCH : PITCH, ds = (sign & 2) ? -PITCH : PITCH;
        int input = (ss < 0 ? h : 1) * PITCH + unit;
        int target = (ds < 0 ? h : 1) * PITCH + unit;
        int edges[4] = {!cx, !cy, cx + 1 == NX, cy + 1 == NY};
        sps.pixel_shift = shift; sps.hshift[c] = hx; sps.vshift[c] = vy;
        for (int k = 0; k < 2; k++) {
            pattern(hor[k], CACHE, 5); pattern(vert[k], CACHE, 70);
        }
        for (int top = 1; top >= 0; top--) {
            for (int k = 0; k < 2; k++) {
                fc.tab.sao_pixel_buffer_h[c] = hor[k]; fc.tab.sao_pixel_buffer_v[c] = vert[k];
                (k ? copy_ctb_to_hv : stock_cache)(&fc, src + input, ss, x >> hx, y >> vy,
                                                   w, h, c, cx, cy, top);
            }
            if (memcmp(hor[0], hor[1], CACHE) || memcmp(vert[0], vert[1], CACHE)) {
                fprintf(stderr, "cache at (%d,%d) format %d flags %d top %d\n", cx, cy, format, sign, top);
                return 1;
            }
            cache++;
        }
        for (int k = 0; k < 2; k++) {
            fc.tab.sao_pixel_buffer_h[c] = hor[k]; fc.tab.sao_pixel_buffer_v[c] = vert[k];
            memset(dest[k], 0xea, SCRATCH);
            (k ? sao_extends_edges : stock_extend)(dest[k] + target, ds, src + input, ss,
                                                   w, h, &fc, x, y, cx, cy, edges, c);
        }
        if (memcmp(dest[0], dest[1], SCRATCH)) {
            fprintf(stderr, "halo at (%d,%d) format %d flags %d\n", cx, cy, format, sign);
            return 1;
        }
        extension++;
        for (int vertical = 0; vertical < 2; vertical++)
        for (int pos = 1; pos < (vertical ? w : h); pos++) {
            for (int k = 0; k < 2; k++) {
                memset(dest[k], 0xbe, SCRATCH);
                (k ? sao_restore_vb : stock_vb)(dest[k] + target, ds, src + input,
                                                ss, w, h, pos, shift, vertical);
            }
            if (memcmp(dest[0], dest[1], SCRATCH)) {
                fprintf(stderr, "virtual boundary at %d, vertical %d, %dx%d, signs %d\n",
                        pos, vertical, w, h, sign);
                return 1;
            }
            boundary++;
        }
    }
    printf("%u cache phases, %u full halo planes and %u virtual boundary comparisons\n",
           cache, extension, boundary);
    return controllers();
}
