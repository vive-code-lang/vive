/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/vvc/dec.h"
#include "libavcodec/vvc/ctu.h"
#include "libavcodec/vvc/intra.h"
#include "libavcodec/vvc/ps.h"

#define STOCK(f) __typeof__(ff_vvc_##f) stock_ff_vvc_##f
STOCK(get_top_available);
STOCK(get_left_available);
STOCK(get_mip_size_id);
STOCK(nscale_derive);
STOCK(need_pdpc);
STOCK(ref_filter_flag_derive);
STOCK(intra_pred_angle_derive);
STOCK(intra_inv_angle_derive);
STOCK(wide_angle_mode_mapping);
#undef STOCK

static uint32_t seed = 0xbac51;
static uint32_t random_word(void)
{
    seed ^= seed << 13; seed ^= seed >> 17; return seed ^= seed << 5;
}

#define COMPARE(f, ...) do {                                                    \
    int original = stock_ff_vvc_##f(__VA_ARGS__), actual = ff_vvc_##f(__VA_ARGS__); \
    if (original != actual) {                                                    \
        fprintf(stderr, #f " at case %u: %d vs %d\n", checks, original, actual);  \
        return 1;                                                                \
    }                                                                            \
    checks++;                                                                    \
} while (0)

int main(void)
{
    unsigned checks = 0;
    static CodingUnit cu;
    for (int step = -513; step <= 513; step++)
        if (step) COMPARE(intra_inv_angle_derive, step);
    for (int mode = -96; mode <= 96; mode++)
        COMPARE(ref_filter_flag_derive, mode);
    for (int mode = -14; mode <= 80; mode++) {
        COMPARE(intra_pred_angle_derive, mode);
        COMPARE(need_pdpc, -4, 4, 0, mode, 0);
        COMPARE(need_pdpc, 4, -4, 0, mode, 0);
        for (int w = 1; w <= 128; w *= 2) for (int h = 1; h <= 128; h *= 2) {
            COMPARE(get_mip_size_id, w, h);
            if (mode <= INTRA_HORZ || mode >= INTRA_VERT) COMPARE(nscale_derive, w, h, mode);
            for (int flag = 0; flag < 2; flag++) for (int ref = 0; ref <= 3; ref++)
                COMPARE(need_pdpc, w, h, flag, mode, ref);
            cu.cb_width = 4 << (random_word() % 5); cu.cb_height = 4 << (random_word() % 5);
            for (int split = 0; split < 3; split++) {
                cu.isp_split_type = split;
                for (int c = 0; c < 3; c++) COMPARE(wide_angle_mode_mapping, &cu, w, h, c, mode);
            }
        }
    }
    unsigned modes = checks;
    static VVCFrameContext fc;
    static VVCLocalContext lc;
    static VVCSPS sps;
    static H266RawSPS raw;
    static VVCPPS pps;
    fc.ps.sps = &sps; fc.ps.pps = &pps; sps.r = &raw;
    lc.fc = &fc; lc.cu = &cu;
    for (int trial = 0; trial < 4096; trial++) {
        int log = 5 + random_word() % 3, block = 1 << log;
        sps.ctb_log2_size_y = log;
        sps.hshift[1] = sps.hshift[2] = (trial & 3) != 3;
        sps.vshift[1] = sps.vshift[2] = (trial & 3) == 1;
        raw.sps_entropy_coding_sync_enabled_flag = !!(trial & 4);
        lc.ctb_up_flag = !!(trial & 8); lc.ctb_left_flag = !!(trial & 16);
        cu.x0 = block * (random_word() % 3) + random_word() % block;
        cu.y0 = block * (random_word() % 3) + random_word() % block;
        pps.width = 3 * block + (int)(random_word() % block);
        pps.height = 3 * block + (int)(random_word() % block);
        lc.end_of_tiles_x = (1 + random_word() % 4)*block;
        for (int ch = 0; ch < 2; ch++) {
            int x0 = (cu.x0 & ~(block - 1)) >> sps.hshift[ch];
            int y0 = (cu.y0 & ~(block - 1)) >> sps.vshift[ch];
            lc.num_ras[ch] = trial % 40;
            for (int i = 0; i < lc.num_ras[ch]; i++) {
                ReconstructedArea *a = &lc.ras[ch][i];
                a->x = x0 + 4 * (i % 8); a->y = y0 + 4 * (i / 8);
                a->w = (trial & 64) ? 4 : 1 + random_word() % 9;
                a->h = (trial & 32) ? 4 : 1 + random_word() % 9;
            }
        }
        for (int c = 0; c < 3; c++) for (int placement = 0; placement < 6; placement++) {
            int h = sps.hshift[c], v = sps.vshift[c];
            int boundary_x = (cu.x0 & ~(block - 1)) >> h, boundary_y = (cu.y0 & ~(block - 1)) >> v;
            int x = boundary_x + (int)(random_word() % (block >> h));
            int y = boundary_y + (int)(random_word() % (block >> v));
            if (placement == 1) x = boundary_x;
            if (placement == 2) y = boundary_y;
            if (placement == 3) { x = boundary_x + 4; y = boundary_y + 4; }
            if (placement == 4) { x = pps.width >> h; y = boundary_y; }
            if (placement == 5) { x = boundary_x - 1; y = boundary_y - 1; }
            int length = (int)(random_word() % (2 * block)) - 1;
            COMPARE(get_top_available, &lc, x, y, length, c);
            COMPARE(get_left_available, &lc, x, y, length, c);
        }
    }
    printf("%u mode and %u signed reference-edge results matched\n", modes, checks - modes);
    return 0;
}
