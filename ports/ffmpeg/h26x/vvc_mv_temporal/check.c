/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/vvc/mvs.c"

static void value(int x)
{
    unsigned u = (unsigned)x;
    for (int i = 0; i < 4; i++)
        putchar((u >> (i * 8)) & 255);
}

static void vector(Mv v)
{
    value(v.x);
    value(v.y);
}

static uint32_t state = 212411;
static uint32_t random_word(void)
{
    state ^= state << 13;
    state ^= state >> 17;
    return state ^= state << 5;
}

static unsigned arithmetic(void)
{
    static const int limits[] = { INT32_MIN, -131073, -131072, -65535, -257, -1, 0, 1, 255,
                                  65535, 131071, 131072, INT32_MAX };
    unsigned count = 0;
    for (int i = 0; i < 8192; i++) {
        Mv v = { (int32_t)random_word(), (int32_t)random_word() };
        if (i < FF_ARRAY_ELEMS(limits)) v = (Mv){ limits[i], limits[FF_ARRAY_ELEMS(limits) - 1 - i] };
        for (int r = 0; r <= 12; r++) {
            Mv rounded = v;
            ff_vvc_round_mv(&rounded, i % 5, r);
            vector(rounded);
            count++;
        }
        ff_vvc_clip_mv(&v);
        vector(v);
        count++;
        int td = (int)(random_word() % 445) - 222;
        int tb = (int)(random_word() % 445) - 222;
        if (!td) td = -1;
        ff_vvc_mv_scale(&v, &v, td, tb);
        vector(v);
        count++;
    }
    return count;
}

enum { GRID = 16 };
static VVCFrameContext fc;
static VVCLocalContext lc;
static SliceContext sc;
static VVCSPS sps;
static VVCPPS pps;
static H266RawSPS raw_sps;
static H266RawPictureHeader ph;
static H266RawSliceHeader sh;
static VVCFrame current, col;
static CodingUnit cu;
static MvField stored[GRID * GRID], fields[GRID * GRID];
static RefPicList lists[2];
static uint8_t block_width[GRID * GRID];
static RefPicListTab slice_refs[4], *map[4];

static void setup(int n)
{
    static const uint8_t pred[] = { PF_INTRA, PF_L0, PF_L1, PF_BI, PF_IBC, PF_PLT };
    lc.fc = &fc; lc.sc = &sc; lc.cu = &cu; fc.ref = &current;
    fc.ps.sps = &sps; fc.ps.pps = &pps; sps.r = &raw_sps; fc.ps.ph.r = &ph;
    sc.sh.r = &sh; sc.rpl = lists;
    current.collocated_ref = n % 23 ? &col : NULL;
    col.tab_dmvr_mvf = fields;
    col.rpl_tab = map;
    fc.tab.mvf = stored;
    pps.min_pu_width = pps.min_cb_width = GRID;
    pps.min_pu_height = pps.min_pu_width;
    pps.min_cb_height = pps.min_cb_width;
    fc.tab.cb_width[0] = block_width; block_width[0] = n % 11 != 0;
    sps.min_cb_log2_size_y = 2; cu.pred_mode = MODE_INTER;
    sps.ctb_log2_size_y = 5;
    pps.ctb_width = 2;
    pps.subpic_width[0] = (n % 4) ? 64 : 32;
    pps.subpic_height[0] = (n % 3) ? 64 : 32;
    fc.ps.ph.poc = (n & 1) ? 350 : -27;
    col.poc = (n & 2) ? 180 : -60;
    ph.ph_temporal_mvp_enabled_flag = n % 19 != 0;
    raw_sps.sps_sbtmvp_enabled_flag = n % 17 != 0;
    sh.sh_collocated_from_l0_flag = !!(n & 4);
    sh.sh_slice_type = (n & 8) ? VVC_SLICE_TYPE_B : VVC_SLICE_TYPE_P;
    cu.x0 = (1 + n % 4) * 8;
    cu.y0 = (1 + n / 4 % 4) * 8;
    cu.cb_width = (n % 3 ? 16 : 8);
    cu.cb_height = (n % 5 ? 16 : 8);
    for (int l = 0; l < 2; l++) {
        sh.num_ref_idx_active[l] = (n >> (2 + l)) % 3;
        for (int i = 0; i < 2; i++) {
            lists[l].refs[i].poc = ((n + l + i) % 5 == 0) ? col.poc : fc.ps.ph.poc - 3 * (1 + l + i);
            lists[l].refs[i].is_lt = (n + l + i) % 4 == 0;
        }
    }
    for (int ctb = 0; ctb < 4; ctb++) {
        map[ctb] = &slice_refs[ctb];
        for (int l = 0; l < 2; l++) for (int i = 0; i < 2; i++) {
            VVCRefPic *r = &map[ctb]->refPicList[l].refs[i];
            r->poc = col.poc + ((ctb + n) % 3 == 0 ? 5 : -3 * (1 + l + i));
            r->is_lt = (n + ctb + i + l) % 4 == 0;
        }
    }
    if (n % 29 == 0) {
        /* FFmpeg's picture order differences use signed 32-bit arithmetic. */
        fc.ps.ph.poc = INT32_MIN + 26;
        col.poc = INT32_MAX - 3;
        for (int l = 0; l < 2; l++) for (int i = 0; i < 2; i++) {
            lists[l].refs[i].poc = INT32_MAX - 19 - i;
            for (int ctb = 0; ctb < 4; ctb++)
                map[ctb]->refPicList[l].refs[i].poc = INT32_MIN + ctb + 22;
        }
    }
    for (int i = 0; i < GRID * GRID; i++) {
        MvField *f = &fields[i];
        f->pred_flag = pred[random_word() % FF_ARRAY_ELEMS(pred)];
        for (int l = 0; l < 2; l++) {
            f->ref_idx[l] = random_word() % 2;
            f->mv[l] = (Mv){ (int)(random_word() % 262144) - 131072, (int)(random_word() % 262144) - 131072 };
        }
    }
}

static unsigned sites(void)
{
    unsigned count = 0;
    for (int n = 0; n < 1000; n++) {
        setup(n);
        if (n % 13 == 0) col.tab_dmvr_mvf = NULL;
        if (n % 11 == 0) { cu.cb_width = 4; cu.cb_height = 8; }
        value(ff_vvc_no_backward_pred_flag(&lc));
        for (int idx = 0; idx < 2; idx++) for (int list = 0; list < 2; list++)
            for (int center = 0; center < 2; center++) for (int sub = 0; sub < 2; sub++) {
                Mv v = { 190123, -245052 };
                int found = temporal_luma_motion_vector(&lc, idx, &v, list, center, sub);
                value(found);
                vector(v);
                count++;
            }
    }
    return count;
}

static unsigned subblocks(void)
{
    for (int n = 0; n < 1600; n++) {
        setup(n);
        memset(stored, 0x4e, sizeof(stored));
        NeighbourContext neighbours = { .lc = &lc };
        neighbours.neighbours[A1] = (Neighbour){ .x = 0, .y = 0, .checked = n % 3 != 0, .available = n & 1 };
        stored[0] = (MvField){ .pred_flag = 1 + n % 3, .ref_idx = { 0, 1 },
                               .mv = { { (n % 3 - 1) * 210, 300 }, { -480, (n % 5 - 2) * 155 } } };
        PredictionUnit pu = { 0 };
        pu.mi.num_sb_x = 19; pu.mi.num_sb_y = 37;
        value(sb_temporal_merge_candidate(&lc, &neighbours, &pu));
        value(pu.mi.num_sb_x); value(pu.mi.num_sb_y);
        value(neighbours.neighbours[A1].checked); value(neighbours.neighbours[A1].available);
        for (int i = 0; i < GRID * GRID; i++) {
            const MvField *f = &stored[i];
            value(f->pred_flag);
            /* An unavailable subblock list has no defined motion vector. */
            for (int l = 0; l < 2; l++) if (f->pred_flag & (1 << l)) {
                vector(f->mv[l]);
                value(f->ref_idx[l]);
            }
        }
    }
    return 1600;
}

/* Native FFmpeg divides by zero when an injected short-term reference
 * refers to its own picture. Only the checked candidate runs this probe. */
static int injected_reference(void)
{
    MvField f = { .pred_flag = PF_L0, .mv = { {48, -24} } };
    Mv v = { 101, -99 };
    setup(1);
    for (int i = 0; i < GRID * GRID; i++) fields[i] = f;
    lists[0].refs[0].poc = fc.ps.ph.poc - 3;
    lists[0].refs[0].is_lt = 0;
    for (int c = 0; c < 4; c++) {
        map[c]->refPicList[0].refs[0].poc = col.poc;
        map[c]->refPicList[0].refs[0].is_lt = 0;
    }
    if (temporal_luma_motion_vector(&lc, 0, &v, 0, 1, 0) || v.x || v.y)
        return 1;
    lists[0].refs[0].poc = fc.ps.ph.poc;
    if (!temporal_luma_motion_vector(&lc, 0, &v, 0, 1, 0) || v.x != 48 || v.y != -24)
        return 1;
    lists[0].refs[0].poc = fc.ps.ph.poc - 3;
    lists[0].refs[0].is_lt = 1;
    for (int c = 0; c < 4; c++) map[c]->refPicList[0].refs[0].is_lt = 1;
    if (!temporal_luma_motion_vector(&lc, 0, &v, 0, 1, 0) || v.x != 48 || v.y != -24)
        return 1;
    return 0;
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "--self-reference")) return injected_reference();
    unsigned scalar = arithmetic(), candidates = sites(), grids = subblocks();
    fprintf(stderr, "%u vector arithmetic, %u temporal candidates and %u subblock grids", scalar, candidates, grids);
    return ferror(stdout) != 0;
}
