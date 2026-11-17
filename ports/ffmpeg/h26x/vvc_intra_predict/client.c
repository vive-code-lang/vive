/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/frame.h"
#include "libavcodec/vvc/intra.h"
#include "libavcodec/vvc/dsp.h"

__typeof__(ff_vvc_dsp_init) stock_vvc_dsp_init;
enum { PIXELS = 192, ROWS = 176, PITCH = 2 * PIXELS + 32, SIZE = ROWS * PITCH };
static uint8_t input[SIZE], expected[SIZE], actual[SIZE], imf[48 * 48];
static VVCFrameContext fc;
static VVCLocalContext lc;
static VVCSPS sps;
static VVCPPS pps;
static H266RawSPS raw;
static AVFrame frame;
static CodingUnit cu;
static VVCDSPContext stock, vive;

static void predict(VVCDSPContext *dsp, uint8_t *plane, int x, int y, int w, int h, int c, int negative)
{
    fc.vvcdsp = *dsp;
    for (int i = 0; i < 3; i++) {
        frame.linesize[i] = negative ? -PITCH : PITCH;
        frame.data[i] = plane + (negative ? (ROWS - 1) * PITCH : 0);
    }
    dsp->intra.intra_pred(&lc, x, y, w, h, c);
}

int main(void)
{
    unsigned cases = 0;
    av_force_cpu_flags(0);
    lc.fc = &fc; lc.cu = &cu;
    fc.ps.sps = &sps; sps.r = &raw;
    fc.ps.pps = &pps; fc.frame = &frame; fc.tab.imf = imf;
    pps.width = PIXELS; pps.height = ROWS; pps.min_cb_width = 48;
    sps.min_cb_log2_size_y = 2; sps.ctb_log2_size_y = 6; sps.ctb_size_y = 64;
    lc.end_of_tiles_x = PIXELS;
    for (int depth = 8; depth <= 12; depth += 2) {
        sps.bit_depth = depth; sps.pixel_shift = depth > 8;
        for (int y = 0; y < ROWS; y++) for (int x = 0; x < PITCH / (1 + sps.pixel_shift); x++) {
            unsigned sample = (x * 977 + y * 397 + x*y) & ((1 << depth) - 1);
            uint8_t *p = input + y * PITCH + x * (1 + sps.pixel_shift);
            if (depth == 8) *p = sample;
            else { uint16_t v = sample; memcpy(p, &v, sizeof(v)); }
        }
        stock_vvc_dsp_init(&stock, depth); ff_vvc_dsp_init(&vive, depth);
        for (int mode = 0; mode <= 66; mode++) for (int variant = 0; variant < 96; variant++) {
            int c = variant % 3, hs = c && (variant & 4), vs = c && (variant & 8);
            int w = 4 << ((mode + variant) % 4), h = 4 << ((mode / 3 + variant) % 4);
            int x0 = 64 + (variant % 2) * 8, y0 = 64 + ((variant / 2) % 2) * 8;
            int x = x0 >> hs, y = y0 >> vs;
            /* Physical shape is in luma samples; the two edges index component samples. */
            cu.x0 = x0; cu.y0 = y0; cu.cb_width = w << hs; cu.cb_height = h << vs;
            cu.isp_split_type = variant % 3; cu.intra_pred_mode_c = cu.intra_pred_mode_y = mode;
            cu.mip_chroma_direct_flag = !!(variant & 16); cu.bdpcm_flag[c] = !!(variant & 32);
            cu.intra_luma_ref_idx = (variant / 7) % 4;
            sps.hshift[c] = hs; sps.vshift[c] = vs;
            sps.hshift[0] = sps.vshift[0] = 0;
            lc.ctb_up_flag = !!(variant & 1); lc.ctb_left_flag = !!(variant & 2);
            lc.na.cand_up_left = !!(variant & 4);
            raw.sps_entropy_coding_sync_enabled_flag = !!(variant & 8);
            int ch = c > 0;
            lc.num_ras[ch] = (variant % 5) ? 2 : 0;
            lc.ras[ch][0] = (ReconstructedArea){ .x = 0, .y = 0, .w = PIXELS, .h = y };
            lc.ras[ch][1] = (ReconstructedArea){ .x = 0, .y = y, .w = x, .h = ROWS - y };
            imf[(y0 >> 2) * pps.min_cb_width + (x0 >> 2)] =
                variant % 6 ? 0 : (1 | ((mode & 1) << 1) | (mode % 6 << 2));
            memcpy(expected, input, SIZE); memcpy(actual, input, SIZE);
            int neg = (mode + variant) & 1;
            predict(&stock, expected, x0, y0, w << hs, h << vs, c, neg);
            predict(&vive, actual, x0, y0, w << hs, h << vs, c, neg);
            if (memcmp(actual, expected, SIZE)) {
                int diff = 0;
                while (diff < SIZE && actual[diff] == expected[diff]) diff++;
                fprintf(stderr, "depth %d mode %d variant %d: first byte %d, %u vs stock %u\n",
                        depth, mode, variant, diff, actual[diff], expected[diff]);
                return 1;
            }
            cases++;
        }
    }
    printf("%u complete intra-prediction planes matched (8/10/12 bit, both strides)\n", cases);
    return 0;
}
