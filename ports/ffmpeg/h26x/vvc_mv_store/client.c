/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/vvc/mvs.h"

#define STOCK(fn) __typeof__(ff_vvc_##fn) stock_ff_vvc_##fn
STOCK(set_mvf);
STOCK(set_intra_mvf);
STOCK(store_mvf);
STOCK(store_mv);
STOCK(store_gpm_mvf);
STOCK(store_sb_mvs);
#undef STOCK

enum { SIDE = 34, CELLS = SIDE * SIDE };
typedef struct Output {
    MvField fields[CELLS], dmvr[CELLS];
    Mv cp[2][CELLS * MAX_CONTROL_POINTS];
    int16_t grad_x[2][16], grad_y[2][16];
    int prof[2];
} Output;

static VVCLocalContext lc;
static VVCFrameContext fc;
static VVCFrame frame;
static SliceContext sc;
static VVCSPS sps;
static VVCPPS pps;
static H266RawPictureHeader ph;
static CodingUnit cu;
static RefPicList rpl[2];
static PredictionUnit input;
static unsigned state = 134593;
static unsigned next_word(void)
{
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

static void sample(int trial)
{
    int log = 2 + trial % 3;
    cu.cb_width = 8 << (next_word() % 4);
    cu.cb_height = 8 << (next_word() % 4);
    cu.x0 = 4 * (next_word() % ((128 - cu.cb_width) / 4 + 1));
    cu.y0 = 4 * (next_word() % ((128 - cu.cb_height) / 4 + 1));
    sps.min_cb_log2_size_y = log;
    sps.min_cb_size_y = 1 << log;
    pps.min_cb_width = pps.min_cb_height = (128 >> log) + 2;
    ph.ph_prof_disabled_flag = trial % 11 == 0;
    memset(&input, 0x9b, sizeof(input));
    MotionInfo *mi = &input.mi;
    mi->motion_model_idc = 1 + (trial & 1);
    mi->pred_flag = 1 + next_word() % 3;
    mi->num_sb_x = cu.cb_width >> 2;
    mi->num_sb_y = cu.cb_height >> 2;
    mi->hpel_if_idx = next_word() & 3;
    mi->bcw_idx = next_word() % 5;
    input.gpm_partition_idx = trial % 64;
    for (int list = 0; list < 2; list++) {
        mi->ref_idx[list] = next_word() % 8;
        rpl[list].refs[mi->ref_idx[list]].is_scaled = trial % (3 + list) == 0;
        Mv start = { (int)(next_word() % 262144) - 131072, (int)(next_word() % 262144) - 131072 };
        for (int i = 0; i < 3; i++) {
            int range = trial % 5 == 0 ? 1 : trial % 3 == 0 ? 131072 : 256;
            mi->mv[list][i] = (Mv){ start.x + (int)(next_word() % range) - range / 2,
                                    start.y + (int)(next_word() % range) - range / 2 };
        }
        input.gpm_mv[list].pred_flag = 1 + ((trial >> (6 + list)) & 1);
        input.gpm_mv[list].ref_idx[0] = mi->ref_idx[list];
        input.gpm_mv[list].ref_idx[1] = 7 - mi->ref_idx[list];
        input.gpm_mv[list].mv[0] = mi->mv[list][0];
        input.gpm_mv[list].mv[1] = mi->mv[list][1];
    }
}

static void run(Output *out, int checked, int which, int trial)
{
    PredictionUnit pu = input;
    memset(out, 0x56, sizeof(*out));
    fc.tab.mvf = out->fields;
    frame.tab_dmvr_mvf = out->dmvr;
    fc.tab.cp_mv[0] = out->cp[0];
    fc.tab.cp_mv[1] = out->cp[1];
    if (which == 0)
        (checked ? ff_vvc_set_mvf : stock_ff_vvc_set_mvf)(&lc, cu.x0+1, cu.y0+1, cu.cb_width-1, cu.cb_height-1, &pu.gpm_mv[0]);
    if (which == 1)
        (checked ? ff_vvc_store_mvf : stock_ff_vvc_store_mvf)(&lc, &pu.gpm_mv[1]);
    if (which == 2)
        (checked ? ff_vvc_set_intra_mvf : stock_ff_vvc_set_intra_mvf)(&lc, trial & 1, (PredFlag[]){PF_INTRA, PF_IBC, PF_PLT}[trial % 3], !!(trial & 2));
    if (which == 3)
        (checked ? ff_vvc_store_mv : stock_ff_vvc_store_mv)(&lc, &pu.mi);
    if (which == 4)
        (checked ? ff_vvc_store_gpm_mvf : stock_ff_vvc_store_gpm_mvf)(&lc, &pu);
    if (which == 5)
        (checked ? ff_vvc_store_sb_mvs : stock_ff_vvc_store_sb_mvs)(&lc, &pu);
    memcpy(out->grad_x, pu.diff_mv_x, sizeof(out->grad_x));
    memcpy(out->grad_y, pu.diff_mv_y, sizeof(out->grad_y));
    memcpy(out->prof, pu.cb_prof_flag, sizeof(out->prof));
}

int main(void)
{
    static Output stock, checked;
    lc.fc = &fc; lc.cu = &cu; lc.sc = &sc;
    fc.ps.pps = &pps; fc.ps.sps = &sps; fc.ps.ph.r = &ph;
    fc.ref = &frame; sc.rpl = rpl;
    pps.min_pu_width = pps.min_pu_height = SIDE;
    unsigned profiles = 0, compared = 0;
    for (int trial = 0; trial < 2048; trial++) {
        sample(trial);
        for (int kind = 0; kind < 6; kind++) {
            run(&stock, 0, kind, trial);
            run(&checked, 1, kind, trial);
            if (memcmp(&stock, &checked, sizeof(stock))) {
                const uint8_t *a = (const uint8_t *)&stock, *b = (const uint8_t *)&checked;
                size_t i = 0;
                while (a[i] == b[i]) i++;
                fprintf(stderr, "trial %d callback %d byte %zu: expected %u got %u; CU %dx%d at %d,%d, model %d flags %d\n",
                        trial, kind, i, a[i], b[i], cu.cb_width, cu.cb_height, cu.x0, cu.y0,
                        input.mi.motion_model_idc, input.mi.pred_flag);
                return 1;
            }
            if (kind == 5)
                profiles += (stock.prof[0] == 1) + (stock.prof[1] == 1);
            compared++;
        }
    }
    printf("%u paired motion-field operations matched, including %u enabled affine PROF lists\n", compared, profiles);
    return 0;
}
