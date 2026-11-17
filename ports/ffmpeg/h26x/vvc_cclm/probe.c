/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/vvc/dec.h"
#include "libavcodec/vvc/ctu.h"
#include "libavcodec/vvc/ps.h"
#include "libavutil/cpu.h"
#include "libavutil/frame.h"

enum { W = 96, PITCH = 103, GUARD = 8 };
static VVCFrameContext fc;
static VVCLocalContext lc;
static CodingUnit cu;
static VVCSPS sps;
static H266RawSPS raw;
static VVCPPS pps;
static AVFrame frame;
static uint16_t original[3][PITCH * W + 2 * GUARD];
static uint16_t output[3][PITCH * W + 2 * GUARD];
static uint8_t expected[sizeof(output[0])];
static size_t bytes_compared;
static int trials;

static void fill(const int depth, const int pattern)
{
    unsigned state = 0x56f82ac4, mask = (1u << depth) - 1;
    for (int p = 0; p < 3; p++)
        for (unsigned i = 0; i < PITCH * W + 2 * GUARD; i++) {
            state ^= state << 13; state ^= state >> 17; state ^= state << 5;
            unsigned d = pattern == 0 ? 10 + p : pattern == 1 ? ((i + p) & 1) * mask :
                         pattern == 2 ? (i * (p + 5) ^ (i >> 2)) & mask : state & mask;
            if (depth == 8) ((uint8_t *)original[p])[i] = d;
            else original[p][i] = d;
        }
}

/* Record exactly the regions already reconstructed above/left of the coding
 * unit, in each component's own coordinates. The extended edge sometimes
 * stops at two chroma samples, exercising the duplicated two-point model. */
static void neighbors(const int x, const int y, int mask, int partial)
{
    lc.ctb_up_flag = (mask & 1) && y != 0;
    lc.ctb_left_flag = (mask & 2) && x != 0;
    for (int c = 0; c < 2; c++) {
        int cx = x >> sps.hshift[c], cy = y >> sps.vshift[c], n = 0;
        int length = c && partial ? 2 : W;
        if (lc.ctb_up_flag) lc.ras[c][n++] = (ReconstructedArea){cx, cy - 1, length, 1};
        if (lc.ctb_left_flag) lc.ras[c][n++] = (ReconstructedArea){cx - 1, cy, 1, length};
        lc.num_ras[c] = n;
    }
}

static int trial(const VVCDSPContext *dsp, int depth, int mode, int x, int y,
                 int w, int h, int mask, int variant, int compare)
{
    int unit = depth == 8 ? 1 : 2;
    memcpy(output, original, sizeof(output));
    cu.x0 = x; cu.y0 = y; cu.intra_pred_mode_c = mode;
    neighbors(x, y, mask, variant & 2);
    for (int c = 0; c < 3; c++) {
        int ph = W >> sps.vshift[c];
        int reverse = (variant ^ c) & 1;
        frame.data[c] = (uint8_t *)output[c] + (GUARD + (reverse ? (ph - 1) * PITCH : 0)) * unit;
        frame.linesize[c] = (reverse ? -PITCH : PITCH) * unit;
    }
    dsp->intra.intra_cclm_pred(&lc, x, y, w, h);
    if (memcmp(output[0], original[0], sizeof(output[0]))) return 1;
    /* Include every chroma sample, padding byte and guard, so accidental
     * stores outside the requested block are compared to the original too. */
    for (int c = 1; c < 3; c++) {
        size_t n = ((W >> sps.vshift[c]) * PITCH + 2 * GUARD) * unit;
        if (compare) {
            if (fread(expected, 1, n, stdin) != n || memcmp(expected, output[c], n)) {
                fprintf(stderr, "mismatch depth %d c%d mode %d shifts %d/%d xy %d,%d wh %d,%d neighbors %d variant %d\n",
                        depth,c,mode,sps.hshift[c],sps.vshift[c],x,y,w,h,mask,variant);
                return 1;
            }
        } else if (fwrite(output[c], 1, n, stdout) != n) return 1;
        bytes_compared += n;
    }
    trials++;
    return 0;
}

int main(int argc, char **argv)
{
    static const int sites[][2] = {{0,0},{0,24},{24,0},{32,32},{24,40},{32,40},{40,32},{24,24}};
    static const int sizes[][2] = {{4,4},{8,16},{32,8},{16,32}};
    if (argc != 2 || (strcmp(argv[1], "write") && strcmp(argv[1], "compare"))) return 2;
    int compare = !strcmp(argv[1], "compare");
    fc.frame = &frame; fc.ps.sps = &sps; fc.ps.pps = &pps; sps.r = &raw;
    lc.fc = &fc; lc.cu = &cu; lc.end_of_tiles_x = W;
    sps.ctb_log2_size_y = 5; pps.width = pps.height = W;
    av_force_cpu_flags(0);
    for (int depth = 8; depth <= 12; depth += 2) {
        VVCDSPContext dsp;
        ff_vvc_dsp_init(&dsp, depth);
        for (int variant = 0; variant < 4; variant++) {
            fill(depth, variant);
            raw.sps_chroma_vertical_collocated_flag = variant & 1;
            raw.sps_entropy_coding_sync_enabled_flag = !(variant & 2);
            for (int format = 0; format < 3; format++) {
                sps.hshift[1] = sps.hshift[2] = format != 0;
                sps.vshift[1] = sps.vshift[2] = format == 2;
                for (int mode = INTRA_LT_CCLM; mode <= INTRA_T_CCLM; mode++)
                    for (int site = 0; site < 8; site++)
                        for (int mask = 0; mask < 4; mask++) {
                            int n = (variant + site + mask) % 4;
                            if (trial(&dsp,depth,mode,sites[site][0],sites[site][1],sizes[n][0],sizes[n][1],
                                      mask,variant,compare)) return 1;
                        }
            }
        }
    }
    if (compare && getchar() != EOF) return 1;
    fprintf(stderr, "%d registered CCLM calls, %zu chroma plane bytes\n",trials,bytes_compared);
    return 0;
}
