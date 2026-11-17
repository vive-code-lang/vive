/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/hevc/hevcdec.h"

static HEVCLocalContext lc;
static int variant, wanted_pred, wanted_part, cases, pcm_errors, transform_errors;
static int partition_calls[8];
static uint8_t skip_grid[64], depth_grid[64];
static int8_t qp_grid[64];

static void observe(int op, int x, int y, int w, int h, int index, int shape)
{
    int values[] = { op, x, y, w, h, index, shape, lc.cu.x, lc.cu.y, lc.cu.pred_mode, lc.cu.part_mode,
                     lc.cu.intra_split_flag, lc.cu.cu_transquant_bypass_flag, lc.cu.max_trafo_depth,
                     lc.tu.is_cu_qp_delta_coded, lc.ct_depth, lc.qp_y, lc.qPy_pred, lc.pu.merge_flag };
    fwrite(values, sizeof(values), 1, stdout);
    fwrite(lc.pu.intra_pred_mode, 1, 4, stdout);
}

static int flag(int op, int value) { observe(op, 0, 0, 0, 0, 0, 0); return value; }
#define ff_hevc_cu_transquant_bypass_flag_decode(ctx) flag(1, !!(variant & 2))
#define ff_hevc_pred_mode_decode(ctx) flag(2, wanted_pred)
#define ff_hevc_part_mode_decode(ctx, sps, shift) flag(3, wanted_part)
#define ff_hevc_pcm_flag_decode(ctx) flag(4, !!(variant & 4))
#define ff_hevc_no_residual_syntax_flag_decode(ctx) flag(5, !!(variant & 4))
static int skip_value(const uint8_t *grid, int lx, int ly, int cx, int cy, int stride)
{
    observe(6, lx, ly, cx, cy, stride, grid[cy * stride + cx]);
    return variant & 1;
}
#define ff_hevc_skip_flag_decode(ctx, grid, lx, ly, cx, cy, stride) skip_value(grid, lx, ly, cx, cy, stride)
#define set_deblocking_bypass(grid, sps, x, y, shift) observe(7, x, y, shift, (sps)->log2_min_cb_size, 0, 0)
#define intra_prediction_unit_default_value(ctx, layer, sps, x, y, shift) observe(8, x, y, shift, (ctx)->ct_depth, 0, 0)
#define intra_prediction_unit(ctx, layer, sps, x, y, shift) observe(9, x, y, shift, (ctx)->ct_depth, 0, 0)
#define ff_hevc_deblocking_boundary_strengths(ctx, layer, pps, x, y, shift) observe(10, x, y, shift, (ctx)->ct_depth, 0, 0)
static int raw(HEVCLocalContext *ctx, int x, int y, int shift)
{
    observe(11, x, y, shift, ctx->ct_depth, 0, 0);
    if (variant & 8) { pcm_errors++; return AVERROR_INVALIDDATA; }
    return 0;
}
#define hls_pcm_sample(ctx, layer, pps, x, y, shift) raw(ctx, x, y, shift)
static void prediction(HEVCLocalContext *ctx, int x, int y, int w, int h, int shift, int k, int shape)
{
    observe(12, x, y, w, h, k, shape);
    partition_calls[ctx->cu.part_mode]++;
    ctx->pu.merge_flag = !!(variant & 8);
}
#define hls_prediction_unit(ctx, layer, pps, sps, x, y, w, h, shift, k, shape) prediction(ctx, x, y, w, h, shift, k, shape)
static int transform(HEVCLocalContext *ctx, int x, int y, int shift, const int cb[2], const int cr[2])
{
    observe(13, x, y, shift, cb[0] | (cb[1] << 1), cr[0] | (cr[1] << 1), 0);
    ctx->tu.is_cu_qp_delta_coded = !(variant & 2);
    ctx->qp_y = -8;
    if (variant & 8) { transform_errors++; return AVERROR_INVALIDDATA; }
    return 0;
}
#define hls_transform_tree(ctx, layer, pps, sps, x, y, x1, y1, x2, y2, shift, size, depth, block, a, b) transform(ctx, x, y, shift, a, b)
static void quant(HEVCLocalContext *ctx, int x, int y, int shift) { observe(14, x, y, shift, 0, 0, 0); ctx->qp_y = 24; }
#define ff_hevc_set_qPy(ctx, layer, pps, x, y, shift) quant(ctx, x, y, shift)

#if VIVE_TEST_CODING_TREE
#include <hevc_cu_context.h>
#define CONFIG_LIBVIVE_HEVC_CU 1
#include "checked_depth.h"
#include <hevc_coding_unit_adapter.h>
#define hls_coding_unit ff_vive_cu_decode
bool ff_vive_ct_inherit(uint64_t job);
bool ff_vive_ct_inherit(uint64_t job) { lc.qPy_pred = lc.qp_y; return true; }
#else
#include "stock_unit.h"
#endif

int main(void)
{
    static HEVCContext s;
    static HEVCLayerContext l;
    static HEVCSPS sps;
    static HEVCPPS pps;
    lc.parent = &s;
    sps.log2_min_cb_size = 3;
    sps.log2_ctb_size = 6;
    sps.min_cb_width = sps.min_cb_height = 8;
    sps.max_transform_hierarchy_depth_inter = 2;
    sps.max_transform_hierarchy_depth_intra = 3;
    sps.pcm_enabled = 1;
    sps.pcm.log2_min_pcm_cb_size = 3;
    sps.pcm.log2_max_pcm_cb_size = 5;
    l.skip_flag = skip_grid;
    l.tab_ct_depth = depth_grid;
    l.qp_y_tab = qp_grid;
    for (int slice = 0; slice < 3; slice++)
        for (int shift = 3; shift <= 6; shift++)
            for (wanted_pred = 0; wanted_pred < 2; wanted_pred++)
                for (wanted_part = 0; wanted_part < 8; wanted_part++)
                    for (variant = 0; variant < 16; variant++) {
                        memset(skip_grid, 0x5a, sizeof(skip_grid));
                        memset(depth_grid, 0xa5, sizeof(depth_grid));
                        memset(qp_grid, 0x66, sizeof(qp_grid));
                        memset(&lc.cu, 0, sizeof(lc.cu));
                        memset(&lc.pu, 0x82, sizeof(lc.pu));
                        lc.qp_y = -3; lc.qPy_pred = -2; lc.ct_depth = 6 - shift;
                        lc.tu.is_cu_qp_delta_coded = 0;
                        pps.cu_qp_delta_enabled_flag = !!(variant & 4);
                        pps.diff_cu_qp_delta_depth = wanted_part % 3;
                        pps.transquant_bypass_enable_flag = !!(variant & 6);
                        s.sh.slice_type = slice;
                        s.sh.disable_deblocking_filter_flag = !!(variant & 2);
                        sps.pcm_loop_filter_disabled = !!(variant & 8);
                        int x = variant & 1 ? 64 - (1 << shift) : 0;
                        int y = variant & 2 ? 64 - (1 << shift) : 0;
                        int ret = hls_coding_unit(&lc, &s, &l, &pps, &sps, x, y, shift);
                        observe(15, x, y, shift, ret, 0, 0);
                        fwrite(skip_grid, sizeof(skip_grid), 1, stdout);
                        fwrite(qp_grid, sizeof(qp_grid), 1, stdout);
                        fwrite(depth_grid, sizeof(depth_grid), 1, stdout);
                        cases++;
                    }
    fprintf(stderr, "%d coding units, %d PCM errors and %d transform errors; partition visits",
            cases, pcm_errors, transform_errors);
    for (int i = 0; i < 8; i++) {
        fprintf(stderr, " %d", partition_calls[i]);
        if (!partition_calls[i]) return 2;
    }
    fprintf(stderr, "\n");
    return !pcm_errors || !transform_errors || ferror(stdout);
}
