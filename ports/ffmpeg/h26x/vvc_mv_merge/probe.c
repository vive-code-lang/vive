/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/vvc/mvs.h"

__typeof__(ff_vvc_luma_mv_merge_mode) stock_ff_vvc_luma_mv_merge_mode;
__typeof__(ff_vvc_luma_mv_merge_gpm) stock_ff_vvc_luma_mv_merge_gpm;
__typeof__(ff_vvc_mvp) stock_ff_vvc_mvp;
__typeof__(ff_vvc_affine_mvp) stock_ff_vvc_affine_mvp;

enum { GRID = 16, CELLS = GRID * GRID };
static VVCFrameContext fc;
static VVCLocalContext lc;
static VVCSPS sps;
static VVCPPS pps;
static H266RawSPS raw_sps;
static H266RawPictureHeader ph;
static H266RawSliceHeader sh;
static SliceContext sc;
static CodingUnit cu;
static EntryPoint ep;
static VVCFrame current, colocated;
static RefPicList lists[2];
static RefPicListTab collocated_lists, *refs[4];
static MvField grid[CELLS], col_grid[CELLS];
static Mv control[2][CELLS * MAX_CONTROL_POINTS];
static int pos_x[CELLS], pos_y[CELLS];
static uint8_t widths[CELLS], heights[CELLS], models[CELLS];
static uint32_t rng = 0x987cb54a;

static uint32_t random_word(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 17;
    return rng ^= rng << 5;
}

static MvField field(unsigned id)
{
    MvField result = { 0 };
    result.pred_flag = id % 4;
    result.hpel_if_idx = (id >> 2) & 1;
    result.bcw_idx = (id >> 3) % 5;
    result.ciip_flag = (id >> 11) & 1;
    for (int l = 0; l < 2; l++) {
        result.mv[l].x = (int)((id * (37u + l)) % 260001) - 130000;
        result.mv[l].y = (int)((id * (619u - l)) % 260001) - 130000;
        result.ref_idx[l] = (id >> (3 + 2*l)) & 3;
    }
    return result;
}

static void init(void)
{
    lc.fc = &fc;
    lc.sc = &sc;
    lc.cu = &cu;
    lc.ep = &ep;
    fc.ps.sps = &sps;
    fc.ps.pps = &pps;
    fc.ps.ph.r = &ph;
    fc.ps.ph.poc = 47;
    fc.ref = &current;
    sps.r = &raw_sps;
    sps.min_cb_log2_size_y = 2;
    sps.ctb_log2_size_y = 5;
    sps.ctb_size_y = 32;
    pps.width = pps.height = 64;
    pps.min_pu_width = pps.min_pu_height = pps.min_cb_width = pps.min_cb_height = GRID;
    pps.subpic_width[0] = pps.subpic_height[0] = 64;
    pps.ctb_width = 2;
    lc.end_of_tiles_x = lc.end_of_tiles_y = 64;
    col_grid[0] = field(1);
    fc.tab.mvf = grid;
    colocated.tab_dmvr_mvf = col_grid;
    colocated.poc = 43;
    colocated.rpl_tab = refs;
    for (int i = 0; i < 4; i++) refs[i] = &collocated_lists;
    fc.tab.cb_width[0] = widths; fc.tab.cb_height[0] = heights;
    fc.tab.cb_pos_x[0] = pos_x; fc.tab.cb_pos_y[0] = pos_y;
    fc.tab.mmi = models;
    for (int l = 0; l < 2; l++) fc.tab.cp_mv[l] = control[l];
    sc.sh.r = &sh;
    sc.rpl = lists;
    cu.pred_mode = MODE_INTER;
    for (int i = 0; i < CELLS; i++) {
        pos_x[i] = 4 * (i % GRID);
        pos_y[i] = 4 * (i / GRID);
        heights[i] = 4;
    }
}

static void prepare(int sample)
{
    cu.x0 = 8 + 4 * (random_word() % 9);
    cu.y0 = 8 + 4 * (random_word() % 9);
    cu.cb_width = 4 << (sample % 3);
    cu.cb_height = 4 << ((sample / 3) % 3);
    sps.log2_parallel_merge_level = 2 + sample % 4;
    sps.max_num_merge_cand = 1 + sample % MRG_MAX_NUM_CANDS;
    raw_sps.sps_entropy_coding_sync_enabled_flag = !!(sample & 16);
    lc.ctb_left_flag = lc.ctb_up_left_flag = !!(sample & 1);
    lc.ctb_up_flag = lc.ctb_up_right_flag = !!(sample & 2);
    current.collocated_ref = (sample & 4) ? &colocated : NULL;
    ph.ph_temporal_mvp_enabled_flag = !!(sample & 8);
    sh.sh_slice_type = (sample & 1) ? VVC_SLICE_TYPE_B : VVC_SLICE_TYPE_P;
    sh.sh_collocated_from_l0_flag = !!(sample & 32);
    for (int l = 0; l < 2; l++) {
        sh.num_ref_idx_active[l] = 1 + random_word() % 4;
        for (int i = 0; i < 4; i++) {
            /* A short-term reference is a different picture. Crossing the current
             * POC still exercises forward and backward temporal scaling. */
            const int current_poc = 40 + (int)((i + l + sample) % 9);
            const int colocated_poc = 36 + (int)((i + l + sample) % 9);
            lists[l].refs[i].poc = current_poc + (current_poc >= fc.ps.ph.poc);
            collocated_lists.refPicList[l].refs[i].poc = colocated_poc + (colocated_poc >= colocated.poc);
            lists[l].refs[i].is_lt = collocated_lists.refPicList[l].refs[i].is_lt = !!(sample & 64);
        }
    }
    unsigned n = (sample & 128) ? 4 : 2047;
    for (int i = 0; i < CELLS; i++) {
        grid[i] = field(random_word() % n);
        col_grid[i] = field(random_word() % n);
        widths[i] = (random_word() & 3) ? 4 : 0;
        models[i] = random_word() % 3;
        for (int l = 0; l < 2; l++)
            for (int j = 0; j < MAX_CONTROL_POINTS; j++)
                control[l][MAX_CONTROL_POINTS*i+j] = (Mv){ (int)(random_word() % 1001) - 500, (int)(random_word() % 1001) - 500 };
    }
    ep.num_hmvp = sample % (MAX_NUM_HMVP_CANDS + 1);
    for (int i = 0; i < ep.num_hmvp; i++)
        ep.hmvp[i] = (sample & 16) ? grid[((cu.y0-1)/4)*GRID + (cu.x0+cu.cb_width-1)/4] : field(1 + random_word() % n);
}

static int same(const MvField *a, const MvField *b)
{
    if (a->pred_flag != b->pred_flag || a->bcw_idx != b->bcw_idx ||
        a->ciip_flag != b->ciip_flag || a->hpel_if_idx != b->hpel_if_idx)
        return 0;
    for (int l = 0; l < 2; l++)
        if ((a->pred_flag & (1 << l)) &&
            (a->ref_idx[l] != b->ref_idx[l] || memcmp(a->mv + l, b->mv + l, sizeof(Mv))))
            return 0;
    return 1;
}

int main(void)
{
    unsigned merges = 0, geometric = 0, predictors = 0, affine = 0;
    init();
    for (int sample = 0; sample < 2048; sample++) {
        prepare(sample);
        const int limit = sps.max_num_merge_cand;
        for (int i = 0; i < limit; i++) {
            MvField a[2], b[2];
            stock_ff_vvc_luma_mv_merge_mode(&lc, i, sample & 1, a);
            ff_vvc_luma_mv_merge_mode(&lc, i, sample & 1, b);
            if (!same(a,b)) {
                fprintf(stderr, "sample %d merge %d: flag %d/%d mv[0] %d,%d/%d,%d\n",
                        sample, i, a->pred_flag, b->pred_flag, a->mv[0].x,a->mv[0].y,b->mv[0].x,b->mv[0].y);
                return 1;
            }
            merges++;
            for (int j = 0; j < limit-1; j++) {
                const int pair[2] = { i, j };
                stock_ff_vvc_luma_mv_merge_gpm(&lc, pair, a);
                ff_vvc_luma_mv_merge_gpm(&lc, pair, b);
                if (memcmp(a,b,sizeof(a))) {
                    fprintf(stderr, "sample %d GPM %d,%d\n", sample, i, j);
                    return 1;
                }
                geometric++;
            }
        }
        for (int mask = PF_L0; mask <= PF_BI; mask++) for (int v = 0; v < 4; v++) {
            const int flags[2] = { v & 1, v >> 1 };
            const int shift = (sample % 4) * 2;
            MotionInfo input, a, b;
            memset(&input, 0x55, sizeof(input));
            input.pred_flag = mask;
            input.motion_model_idc = (sample & 1) ? MOTION_4_PARAMS_AFFINE : MOTION_6_PARAMS_AFFINE;
            input.ref_idx[0] = (sample + v) % 4;
            input.ref_idx[1] = (sample + mask) % 4;
            a = b = input;
            stock_ff_vvc_mvp(&lc, flags, shift, &a);
            ff_vvc_mvp(&lc, flags, shift, &b);
            if (memcmp(&a,&b,sizeof(a))) {
                fprintf(stderr, "sample %d MVP %d flags %d\n",sample,mask,v);
                return 1;
            }
            predictors++;
            a = b = input;
            stock_ff_vvc_affine_mvp(&lc, flags, shift, &a);
            ff_vvc_affine_mvp(&lc, flags, shift, &b);
            if (memcmp(&a,&b,sizeof(a))) {
                fprintf(stderr, "sample %d affine %d flags %d\n",sample,mask,v);
                return 1;
            }
            affine++;
        }
    }
    printf("%u ordinary merge, %u GPM pairs, %u translational MVP, %u affine MVP results matched\n",
           merges, geometric, predictors, affine);
    return 0;
}
