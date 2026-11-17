/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/vvc/mvs.h"
#include "vive_vvc_mv_affine.h"

__typeof__(ff_vvc_sb_mv_merge_mode) stock_sb_mv_merge_mode;
__typeof__(ff_vvc_affine_mvp) stock_affine_mvp;
void reference_affine_model(int, const MvField *, const MvField *, const MvField *, int, int, MotionInfo *);

enum { PITCH = 24, CELLS = PITCH * PITCH };
typedef struct Tables {
    MvField motion[CELLS];
    Mv cp[2][CELLS * MAX_CONTROL_POINTS];
} Tables;
typedef struct State {
    Tables written;
    PredictionUnit pu;
} State;

static VVCLocalContext lc;
static VVCFrameContext fc;
static VVCFrame current, previous;
static RefPicListTab previous_rpl, *ctu_rpl[16];
static MvField colocated[CELLS];
static VVCSPS sps;
static VVCPPS pps;
static H266RawSPS raw;
static H266RawPictureHeader ph;
static H266RawSliceHeader sh;
static SliceContext sc;
static RefPicList rpl[2];
static CodingUnit cu;
static int x_pos[CELLS], y_pos[CELLS];
static uint8_t models[CELLS], widths[CELLS], heights[CELLS];
static Tables initial;
static uint32_t seed = 4149821;

static uint32_t random_word(void)
{
    seed ^= seed << 13; seed ^= seed >> 17; return seed ^= seed << 5;
}

static uint64_t packed(Mv mv)
{
    return (uint32_t)mv.x | ((uint64_t)(uint32_t)mv.y << 32);
}

static Mv motion(int extent)
{
    return (Mv){ (int)(random_word() % (2 * extent)) - extent,
                 (int)(random_word() % (2 * extent)) - extent };
}

static void prepare(int sample)
{
    lc.fc = &fc; lc.sc = &sc; lc.cu = &cu;
    sc.sh.r = &sh; sc.rpl = rpl;
    fc.ps.sps = &sps; fc.ps.pps = &pps; fc.ps.ph.r = &ph; fc.ref = &current;
    sps.r = &raw; sps.min_cb_log2_size_y = 2; sps.min_cb_size_y = 4;
    sps.ctb_log2_size_y = 5 + (sample & 1); sps.ctb_size_y = 1 << sps.ctb_log2_size_y;
    sps.log2_parallel_merge_level = 2 + (sample / 5) % 4;
    raw.sps_affine_enabled_flag = sample % 9 != 0;
    raw.sps_6param_affine_enabled_flag = !!(sample & 2);
    raw.sps_entropy_coding_sync_enabled_flag = !!(sample & 4);
    ph.ph_temporal_mvp_enabled_flag = !!(sample & 8);
    ph.ph_prof_disabled_flag = !!(sample & 16);
    sh.sh_slice_type = (sample & 32) ? VVC_SLICE_TYPE_B : VVC_SLICE_TYPE_P;
    pps.width = pps.height = PITCH * 4;
    pps.min_cb_width = pps.min_pu_width = pps.min_cb_height = pps.min_pu_height = PITCH;
    pps.ctb_width = pps.ctb_height = (pps.width + sps.ctb_size_y - 1) / sps.ctb_size_y;
    pps.subpic_width[0] = pps.width; pps.subpic_height[0] = pps.height;
    pps.min_pu_height = pps.min_pu_width;
    pps.min_cb_height = pps.min_cb_width;
    lc.ctb_up_flag = lc.ctb_up_left_flag = !!(sample & 64);
    lc.ctb_up_right_flag = lc.ctb_left_flag = !!(sample & 128);
    lc.end_of_tiles_x = pps.width;
    cu.pred_mode = MODE_INTER; cu.x0 = 16 + 8 * (sample % 6); cu.y0 = 16 + 8 * ((sample / 3) % 6);
    cu.cb_width = 8 << (sample % 3); cu.cb_height = 8 << ((sample / 4) % 3);
    fc.tab.cb_pos_x[0] = x_pos; fc.tab.cb_pos_y[0] = y_pos;
    fc.tab.mmi = models; fc.tab.cb_width[0] = widths; fc.tab.cb_height[0] = heights;
    for (int l = 0; l < 2; l++) {
        rpl[l].nb_refs = 3;
        for (int r = 0; r < 3; r++) {
            rpl[l].refs[r].poc = r * 4 + (sample & 1 ? l : 0);
            rpl[l].refs[r].is_scaled = ((r + sample) % 5) == 0;
        }
    }
    for (int l = 0; l < 2; l++) {
        sh.num_ref_idx_active[l] = 2;
        previous_rpl.refPicList[l] = rpl[l];
    }
    for (int i = 0; i < 16; i++) ctu_rpl[i] = &previous_rpl;
    previous.rpl_tab = ctu_rpl;
    previous.tab_dmvr_mvf = colocated;
    previous.poc = 16;
    fc.ps.ph.poc = 32;
    for (int i = 0; i < CELLS; i++) {
        colocated[i] = (MvField){ .pred_flag = PF_BI, .ref_idx = {i % 3, (i / 3) % 3},
                                  .mv = {{(i % 19) - 9, (i % 17) - 8}, {(i % 37) - 18, (i % 3) - 1}} };
        const int x = (i % PITCH) * 4, y = (i / PITCH) * 4;
        const int w = 4 << ((i + sample) % 3), h = 4 << ((i / 3 + sample) % 3);
        x_pos[i] = x & -w; y_pos[i] = y & -h;
        widths[i] = w; heights[i] = h;
        models[i] = sample % 5 ? random_word() % 3 : 0;
        MvField *f = &initial.motion[i];
        f->pred_flag = ((sample / 4) & 1) ? PF_BI : random_word() % 4;
        f->bcw_idx = random_word() % 5;
        for (int l = 0; l < 2; l++) {
            f->ref_idx[l] = (sample & 2) ? l : random_word() % 3;
            f->mv[l] = motion(8192);
            for (int j = 0; j < 3; j++) initial.cp[l][3 * i + j] = motion(8192);
        }
    }
}

static void run(State *result, int sample, int checked, int mvp)
{
    result->written = initial;
    fc.tab.mvf = result->written.motion;
    for (int l = 0; l < 2; l++) fc.tab.cp_mv[l] = result->written.cp[l];
    PredictionUnit *pu = &result->pu;
    memset(pu, 0, sizeof(*pu));
    pu->mi.motion_model_idc = 1 + (sample & 1);
    pu->mi.pred_flag = 1 + sample % 3;
    pu->mi.ref_idx[0] = sample % 3; pu->mi.ref_idx[1] = (sample / 3) % 3;
    pu->mi.bcw_idx = 3;
    if (mvp) {
        const int target[] = {sample % 2, (sample / 2) % 2};
        (checked ? ff_vvc_affine_mvp : stock_affine_mvp)(&lc, target, (sample / 3) % 5, &pu->mi);
    } else {
        (checked ? ff_vvc_sb_mv_merge_mode : stock_sb_mv_merge_mode)(&lc, sample % 8, pu);
    }
}

int main(void)
{
    static State reference, checked;
    unsigned selected_temporal = 0;
    for (unsigned sample = 0; sample < 2048; sample++) {
        prepare(sample);
        for (int present = 0; present < 2; present++) {
            current.collocated_ref = present ? &previous : NULL;
            ph.ph_temporal_mvp_enabled_flag = present || (sample & 8);
            raw.sps_sbtmvp_enabled_flag = present && ((sample / 7) & 1);
            for (int mvp = 0; mvp < 2; mvp++) {
                run(&reference, sample, 0, mvp); run(&checked, sample, 1, mvp);
                if (present && !mvp && !reference.pu.inter_affine_flag) selected_temporal++;
                if (memcmp(&reference, &checked, sizeof(reference))) {
                    fprintf(stderr, "%s %s-reference case %u differs: motion=%d cp=%d prediction=%d\n",
                            mvp ? "MVP" : "merge", present ? "collocated" : "missing", sample,
                            memcmp(reference.written.motion, checked.written.motion, sizeof(initial.motion)),
                            memcmp(reference.written.cp, checked.written.cp, sizeof(initial.cp)),
                            memcmp(&reference.pu, &checked.pu, sizeof(reference.pu)));
                    return 1;
                }
            }
        }
    }
    av_assert0(selected_temporal);
    for (int sample = 0; sample < 8192; sample++) for (int model = 0; model < 6; model++) {
        int w = 4 << (sample % 6), h = 4 << ((sample / 7) % 6);
        MvField a = { .pred_flag = PF_L0 }, b = a, c = a;
        a.mv[0] = motion(131072); b.mv[0] = motion(131072); c.mv[0] = motion(131072);
        MotionInfo expected = { 0 };
        uint64_t got[3];
        reference_affine_model(model, &a, &b, &c, w, h, &expected);
        if (!vive_vvc_affine_construct(model, packed(a.mv[0]), packed(b.mv[0]), packed(c.mv[0]), w, h,
                                       &got[0], &got[1], &got[2])) return 1;
        for (int j = 0; j < 2 + (model < 4); j++)
            if (got[j] != packed(expected.mv[0][j])) {
                fprintf(stderr, "construction %d, case %d, point %d differs\n", model, sample, j);
                return 1;
            }
    }
    printf("8192 affine and full motion-field states, %u selected subblock temporal candidates; "
           "49152 constructions matched\n", selected_temporal);
    return 0;
}
