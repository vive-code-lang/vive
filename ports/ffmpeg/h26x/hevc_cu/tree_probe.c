/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/hevc/hevcdec.h"

static unsigned split_mode, seed, end_after, fail_at, leaves;
static unsigned cases, splits, units, stops, refusals;

static void observe(unsigned event, HEVCLocalContext *lc, int x, int y, int shift)
{
    int fields[] = { event, x, y, shift, lc->ct_depth, lc->qp_y, lc->qPy_pred,
                     lc->tu.is_cu_qp_delta_coded, lc->tu.cu_qp_delta,
                     lc->tu.is_cu_chroma_qp_offset_coded };
    fwrite(fields, sizeof(fields), 1, stdout);
}

static int split_probe(HEVCLocalContext *lc, const uint8_t *table, const HEVCSPS *sps,
                       int depth, int x, int y)
{
    unsigned key = (x * 0x2a9u) ^ (y * 0x5a7u) ^ (depth * 0x269u) ^ seed;
    observe(0, lc, x, y, depth);
    splits++;
    return split_mode == 1 || (split_mode == 2 && (key ^ (key >> 5)) % 4 != 0);
}

static int unit_probe(HEVCLocalContext *lc, const HEVCContext *s, const HEVCLayerContext *l,
                      const HEVCPPS *pps, const HEVCSPS *sps, int x, int y, int shift)
{
    observe(1, lc, x, y, shift);
    units++;
    leaves++;
    lc->tu.is_cu_qp_delta_coded = 1;
    lc->tu.is_cu_chroma_qp_offset_coded = 1;
    lc->tu.cu_qp_delta = (x + y + leaves) % 13 - 6;
    lc->qp_y = (x ^ (y << 1) ^ shift ^ leaves) % 52;
    if (leaves == fail_at) {
        refusals++;
        return AVERROR_INVALIDDATA;
    }
    return 0;
}

static int end_probe(HEVCLocalContext *lc)
{
    observe(2, lc, 0, 0, 0);
    int stopped = end_after && leaves >= end_after;
    stops += stopped;
    return stopped;
}

#define hls_coding_unit unit_probe
#define ff_hevc_split_coding_unit_flag_decode split_probe
#define ff_hevc_end_of_slice_flag_decode end_probe
#if VIVE_TEST_CODING_TREE
#include <hevc_tree_adapter.h>
#else
#include "stock_tree.h"
#endif

int main(void)
{
    static HEVCContext ctx;
    static HEVCLocalContext lc;
    static HEVCLayerContext layer;
    static HEVCSPS sps;
    static HEVCPPS pps;
    static const unsigned frames[][2] = { {8,8}, {17,9}, {31,32}, {63,51}, {64,64}, {130,97} };
    lc.parent = &ctx;
    for (size_t f = 0; f < sizeof(frames)/sizeof(*frames); f++) {
        sps.width = frames[f][0];
        sps.height = frames[f][1];
        for (unsigned shift = 4; shift <= 6; shift++) {
            sps.log2_ctb_size = shift;
            sps.log2_min_cb_size = 3;
            for (int y = 0; y < sps.height; y += 1 << shift)
                for (int x = 0; x < sps.width; x += 1 << shift)
                    for (split_mode = 0; split_mode < 3; split_mode++)
                        for (seed = 0; seed < 8; seed++) {
                            pps.cu_qp_delta_enabled_flag = seed & 1;
                            pps.diff_cu_qp_delta_depth = seed % (shift - 2);
                            ctx.sh.cu_chroma_qp_offset_enabled_flag = (seed >> 1) & 1;
                            pps.diff_cu_chroma_qp_offset_depth = seed & 7;
                            lc.qp_y = 9;
                            lc.qPy_pred = -1;
                            lc.tu.is_cu_qp_delta_coded = lc.tu.is_cu_chroma_qp_offset_coded = 1;
                            lc.tu.cu_qp_delta = 11;
                            leaves = 0;
                            end_after = seed & 2 ? seed >> 1 : 0;
                            fail_at = seed & 4 ? seed - 3 : 0;
                            int ret = hls_coding_quadtree(&lc, &layer, &pps, &sps, x, y, shift, 0);
                            observe(3, &lc, x, y, ret);
                            cases++;
                        }
        }
    }
    fprintf(stderr, "%u trees, %u split reads, %u leaves, %u slice ends, %u injected refusals\n",
            cases, splits, units, stops, refusals);
    return !stops || !refusals || ferror(stdout);
}
