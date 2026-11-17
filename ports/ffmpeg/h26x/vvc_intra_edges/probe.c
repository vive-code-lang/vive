/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/vvc/dsp.c"

/* Compile this TU in each configured source tree. The stock copy exports
 * its private static worker under a distinct name for the comparison. */
#ifdef VVC_EDGE_ORACLE
#define EDGE_CALL oracle_edges
#else
#define EDGE_CALL candidate_edges
#endif
typedef void EdgeCall(const VVCLocalContext *, IntraEdgeParams *, const uint8_t *,
                      ptrdiff_t, int, int, int, int, int, int, int, int, int, int);
EdgeCall EDGE_CALL;
void EDGE_CALL(const VVCLocalContext *lc, IntraEdgeParams *edge, const uint8_t *src,
               ptrdiff_t stride, int x, int y, int w, int h, int c, int mip,
               int mode, int ref, int pdpc, int depth)
{
    if (depth == 8)
        prepare_intra_edge_params_8(lc, edge, src, stride, x, y, w, h, c, mip, mode, ref, pdpc);
    else if (depth == 10)
        prepare_intra_edge_params_10(lc, edge, (const uint16_t *)src, stride, x, y, w, h, c, mip, mode, ref, pdpc);
    else
        prepare_intra_edge_params_12(lc, edge, (const uint16_t *)src, stride, x, y, w, h, c, mip, mode, ref, pdpc);
}

#ifndef VVC_EDGE_ORACLE
EdgeCall oracle_edges;

enum { SIDE = 256, PITCH = SIDE + 9 };
static uint16_t pixels[PITCH * SIDE];
static VVCLocalContext lc;
static VVCFrameContext fc;
static CodingUnit cu;
static VVCSPS sps;
static H266RawSPS raw;
static VVCPPS pps;
static AVFrame frame;

static int compare(int depth, int w, int h, int mode, int variant)
{
    IntraEdgeParams stock, checked;
    int c = variant % 3, ch = !!c, unit = depth == 8 ? 1 : 2;
    int hs = sps.hshift[c] = ch && (variant & 1);
    int vs = sps.vshift[c] = hs && (variant & 2);
    int x = (64 + ((variant & 2) ? 0 : 12)) >> hs;
    int y = (64 + ((variant & 4) ? 0 : 20)) >> vs;
    int ref = ch ? 0 : (variant / 3) % 4;
    int mip = variant == 11, stride = (variant & 1) ? -PITCH : PITCH;
    uint8_t *start = (uint8_t *)pixels;
    if (stride < 0)
        start += ((SIDE >> vs) - 1) * PITCH * unit;
    frame.data[c] = start;
    const uint8_t *src = start + (x + y * stride) * unit;
    /* The decoder's CABAC reader produces 0, 1, or 2. Exercise the extra
     * template case (3) on blocks with sufficient negative-edge storage. */
    if (ref == 3 && (h == 64 || w == 64)) ref = 2;
    int pdpc = ff_vvc_need_pdpc(w, h, 0, mode, ref);
    cu.x0 = x << hs; cu.y0 = y << vs;
    cu.cb_width = FFMIN(64, 2 * w); cu.cb_height = FFMIN(64, 2 * h);
    cu.isp_split_type = variant == 0 || variant == 7 ? ISP_HOR_SPLIT : ISP_NO_SPLIT;
    lc.na.cand_up_left = (variant + mode + 14) & 1;
    lc.ctb_up_flag = !!(variant & 4);
    lc.ctb_left_flag = !!(variant & 8);
    raw.sps_entropy_coding_sync_enabled_flag = !!(variant & 1);
    lc.num_ras[ch] = 0;
    if (variant & 1)
        lc.ras[ch][lc.num_ras[ch]++] = (ReconstructedArea){ x - 4, y, 4, 5 + variant };
    if (variant & 2)
        lc.ras[ch][lc.num_ras[ch]++] = (ReconstructedArea){ x, y - 4, 7 + variant, 4 };
    memset(&stock, 0xa7, sizeof(stock));
    memset(&checked, 0xa7, sizeof(checked));
    oracle_edges(&lc, &stock, src, stride, x, y, w, h, c, mip, mode, ref, pdpc, depth);
    candidate_edges(&lc, &checked, src, stride, x, y, w, h, c, mip, mode, ref, pdpc, depth);
    size_t at = offsetof(IntraEdgeParams, filter_flag);
    if (memcmp((uint8_t *)&stock + at, (uint8_t *)&checked + at, sizeof(stock) - at) ||
        stock.left - (uint8_t *)&stock != checked.left - (uint8_t *)&checked ||
        stock.top - (uint8_t *)&stock != checked.top - (uint8_t *)&checked) {
        fprintf(stderr, "depth=%d size=%dx%d mode=%d variant=%d ref=%d flag=%d/%d\n",
                depth, w, h, mode, variant, ref, stock.filter_flag, checked.filter_flag);
        return 1;
    }
    return 0;
}

int main(void)
{
    lc.fc = &fc; lc.cu = &cu;
    fc.frame = &frame; fc.ps.sps = &sps; fc.ps.pps = &pps;
    sps.r = &raw; sps.ctb_log2_size_y = 6;
    lc.end_of_tiles_x = pps.width = pps.height = SIDE;
    unsigned trials = 0;
    for (int depth = 8; depth <= 12; depth += 2) {
        unsigned state = 0xb9cd385u;
        for (int i = 0; i < PITCH * SIDE; i++) {
            state = 1664525u * state + 1013904223u;
            if (depth == 8) ((uint8_t *)pixels)[i] = state >> 24;
            else pixels[i] = state >> (32 - depth);
        }
        for (int w = 2; w <= 64; w *= 2)
            for (int h = 2; h <= 64; h *= 2) {
                if (w * h < 16) continue;
                for (int mode = -14; mode <= 80; mode++)
                    for (int variant = 0; variant < 12; variant++) {
                        if (compare(depth, w, h, mode, variant)) return 1;
                        trials++;
                    }
            }
    }
    printf("%u reference preparations matched all four arrays, selected pointers, and filter flag\n", trials);
    return 0;
}
#endif
