/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/frame.h"
#include "libavcodec/vvc/ctu.h"
#include "libavcodec/vvc/dsp.h"
#include "libavcodec/vvc/filter.h"

__typeof__(ff_vvc_alf_filter) stock_ff_vvc_alf_filter;
__typeof__(ff_vvc_alf_copy_ctu_to_hv) stock_ff_vvc_alf_copy_ctu_to_hv;

enum { WIDTH = 88, HEIGHT = 80, COLS = 3, ROWS = 3, CTU_SIDE = 32, PITCH = 2 * WIDTH + 32,
       HBYTES = WIDTH * ROWS * ALF_BORDER_LUMA * 2 + 64, VBYTES = HEIGHT * COLS * ALF_PADDING_SIZE + 64 };

typedef struct Image {
    uint8_t pixels[3][PITCH * HEIGHT], horizontal[3][2][HBYTES], vertical[3][2][VBYTES];
} Image;
static Image stock, checked;
static VVCFrameContext fc;
static VVCLocalContext lc;
static SliceContext sc;
static VVCSPS sps;
static VVCPPS pps;
static H266RawPPS raw_pps;
static H266RawSPS raw_sps;
static H266RawSliceHeader sh;
static ALFParams params[ROWS * COLS];
static VVCALF aps;
static AVFrame frame;
static int16_t slices[ROWS * COLS];
static uint16_t tile_x[COLS], tile_y[ROWS];

static void init_coefficients(void)
{
    for (int i = 0; i < ALF_NUM_FILTERS_LUMA; i++)
        for (int j = 0; j < ALF_NUM_COEFF_LUMA; j++) {
            aps.luma_coeff[i][j] = ((i * 17 + j * 13) % 33) - 16;
            aps.luma_clip_idx[i][j] = (i + j) & 3;
        }
    for (int i = 0; i < ALF_NUM_FILTERS_CHROMA; i++)
        for (int j = 0; j < ALF_NUM_COEFF_CHROMA; j++) {
            aps.chroma_coeff[i][j] = ((i * 11 + j * 3) % 31) - 15;
            aps.chroma_clip_idx[i][j] = (i + 2 * j) & 3;
        }
    for (int c = 0; c < 2; c++) for (int i = 0; i < ALF_NUM_FILTERS_CC; i++)
        for (int j = 0; j < ALF_NUM_COEFF_CC; j++) aps.cc_coeff[c][i][j] = (i + j + 3 * c) % 11 - 5;
}

static void configure(int depth, int format, int test)
{
    const int first_x = 32 + 8 * (test % 4), first_y = 32 + 8 * ((test / 4) % 4);
    lc.fc = &fc; lc.sc = &sc; sc.sh.r = &sh;
    fc.ps.sps = &sps; fc.ps.pps = &pps; sps.r = &raw_sps; pps.r = &raw_pps; fc.frame = &frame;
    pps.ctb_width = COLS; pps.ctb_height = ROWS; pps.width = WIDTH; pps.height = HEIGHT;
    sps.ctb_log2_size_y = 5; sps.ctb_size_y = CTU_SIDE; sps.bit_depth = depth; sps.pixel_shift = depth > 8;
    raw_sps.sps_chroma_format_idc = format;
    sps.hshift[1] = sps.hshift[2] = format == 1 || format == 2;
    sps.vshift[1] = sps.vshift[2] = format == 1;
    raw_pps.pps_loop_filter_across_tiles_enabled_flag = !!(test & 1);
    raw_pps.pps_loop_filter_across_slices_enabled_flag = !!(test & 2);
    raw_sps.sps_loop_filter_across_subpic_enabled_flag[0] = !!(test & 4);
    raw_sps.sps_subpic_ctu_top_left_x[0] = raw_sps.sps_subpic_ctu_top_left_y[0] = 0;
    raw_sps.sps_subpic_width_minus1[0] = 1; raw_sps.sps_subpic_height_minus1[0] = 1;
    raw_sps.sps_virtual_boundaries_enabled_flag = !!(test & 8);
    fc.ps.ph.num_ver_vbs = 2; fc.ps.ph.num_hor_vbs = 2;
    fc.ps.ph.vb_pos_x[0] = first_x; fc.ps.ph.vb_pos_x[1] = 72;
    fc.ps.ph.vb_pos_y[0] = first_y; fc.ps.ph.vb_pos_y[1] = 72;
    tile_x[0] = tile_y[0] = 0;
    tile_x[1] = !!(test & 1); tile_y[1] = !!(test & 4); tile_x[2] = tile_y[2] = 2;
    pps.ctb_to_col_bd = tile_x; pps.ctb_to_row_bd = tile_y; fc.tab.slice_idx = slices;
    fc.tab.alf = params; fc.ps.alf_list[0] = &aps; fc.ps.alf_list[1] = (test % 5) ? &aps : NULL;
    sh.sh_alf_cc_cr_aps_id = 1;
    for (int i = 0; i < ROWS * COLS; i++) {
        slices[i] = ((test + i) % 4) / 2;
        int configuration = (i + test) % 32;
        params[i].ctb_filt_set_idx_y = (i + test) % 17;
        for (int c = 0; c < 3; c++) params[i].ctb_flag[c] = (configuration >> c) & 1;
        for (int c = 0; c < 2; c++) {
            params[i].ctb_cc_idc[c] = configuration & (8 << c) ? 1 + (test + c) % ALF_NUM_FILTERS_CC : 0;
            params[i].alf_ctb_filter_alt_idx[c] = (i + c + test) % ALF_NUM_FILTERS_CHROMA;
        }
    }
}

static void apply(Image *image, int high, int test)
{
    memset(image, 0xa5, sizeof(*image));
    int depth = sps.bit_depth;
    for (int c = 0; c < 3; c++) {
        int w = WIDTH >> sps.hshift[c], h = HEIGHT >> sps.vshift[c];
        frame.linesize[c] = high ? -PITCH : PITCH;
        frame.data[c] = image->pixels[c] + (high ? (h - 1) * PITCH : 0);
        for (int y = 0; y < h; y++) for (int x = 0; x < w; x++) {
            uint16_t sample = (x * 105 + y * 87 + test * 59 + c * 233 + (x ^ y) * 17) & ((1 << depth) - 1);
            uint8_t *p = frame.data[c] + y * frame.linesize[c] + (x << sps.pixel_shift);
            if (sps.pixel_shift) memcpy(p, &sample, sizeof(sample)); else *p = sample;
        }
        for (int i = 0; i < 2; i++) {
            fc.tab.alf_pixel_buffer_h[c][i] = image->horizontal[c][i];
            fc.tab.alf_pixel_buffer_v[c][i] = image->vertical[c][i];
        }
    }
    __typeof__(&ff_vvc_alf_copy_ctu_to_hv) save = image == &stock ? stock_ff_vvc_alf_copy_ctu_to_hv : ff_vvc_alf_copy_ctu_to_hv;
    __typeof__(&ff_vvc_alf_filter) filter = image == &stock ? stock_ff_vvc_alf_filter : ff_vvc_alf_filter;
    for (int cy = 0; cy < ROWS; cy++) for (int cx = 0; cx < COLS; cx++)
        save(&lc, cx * CTU_SIDE, cy * CTU_SIDE);
    for (int cy = 0; cy < ROWS; cy++) for (int cx = 0; cx < COLS; cx++) {
        lc.boundary_flags = (test + 13 * cx + 43 * cy) & 63;
        filter(&lc, cx * CTU_SIDE, cy * CTU_SIDE);
    }
}

int main(void)
{
    unsigned pictures = 0;
    av_force_cpu_flags(0);
    init_coefficients();
    for (int depth = 8; depth <= 12; depth += 2) {
        ff_vvc_dsp_init(&fc.vvcdsp, depth);
        for (int format = 0; format < 4; format++) for (int i = 0; i < 64; i++) {
            configure(depth, format, i);
            apply(&stock, i & 16, i); apply(&checked, i & 16, i);
            if (memcmp(&stock, &checked, sizeof(stock))) {
                const uint8_t *a = (const uint8_t *)&stock, *b = (const uint8_t *)&checked;
                size_t at = 0;
                while (at < sizeof(stock) && a[at] == b[at]) at++;
                fprintf(stderr, "depth %d format %d test %d: byte %zu: stock %d, checked %d\n",
                        depth, format, i, at, a[at], b[at]);
                return 1;
            }
            pictures++;
        }
    }
    printf("%u pictures, %u CTUs and all unfiltered cache and guard bytes matched\n", pictures,pictures*ROWS*COLS);
    return 0;
}
