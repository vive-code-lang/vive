/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/vvc/ctu.c"

void probe_schedule(VVCFrameContext *fc, const SliceContext *sc);

int probe_copied_row(VVCLocalContext *lc, VVCFrameContext *fc, const VVCRefPic *entry,
                     const Mv *motion, int y0, int h);

int main(void)
{
    static H266RawSPS raw_sps;
    static H266RawSliceHeader sh;
    static VVCSPS sps;
    static VVCPPS pps, ref_pps;
    static VVCFrame reference[2][2], current;
    static VVCFrameContext fc;
    static VVCLocalContext lc;
    static MvField motion[32 * 64];
    RefPicList lists[2] = { 0 };
    SliceContext sc = { .rpl = lists };
    CTU ctu;
    CodingUnit *first;
    sc.sh.r = &sh;
    fc.ps.pps = &pps;
    fc.ps.sps = &sps;
    fc.ref = &current;
    fc.tab.cus = &first;
    fc.tab.ctus = &ctu;
    fc.tab.mvf = motion;
    sps.r = &raw_sps;
    pps.min_pu_width = 32;
    pps.subpic_height[0] = 256;
    lc.fc = &fc;
    lc.sc = &sc;
    for (int i = 0; i < 385; i++) {
        CodingUnit cu = { .x0 = 0, .y0 = 24, .cb_width = 16, .cb_height = 8,
                          .tree_type = SINGLE_TREE, .pred_mode = MODE_INTER };
        CodingUnit tail = cu;
        const int format = i == 0 ? 0 : (i >> 1) % 4;
        const int scaled = !i || (i & 1);
        first = &cu;
        raw_sps.sps_chroma_format_idc = format;
        raw_sps.sps_chroma_vertical_collocated_flag = (i >> 3) & 1;
        sps.hshift[1] = format == 1 || format == 2;
        sps.vshift[1] = format == 1;
        ref_pps.subpic_y[0] = i % 3 ? 16 : 0;
        ref_pps.subpic_height[0] = i ? 256 - ref_pps.subpic_y[0] : 512;
        ref_pps.width = ref_pps.subpic_width[0] = 64;
        current.scaling_win.top_offset = i ? (i * 13 % 95) - 47 : -64;
        sh.sh_slice_type = i && i % 13 == 0 ? VVC_SLICE_TYPE_I : VVC_SLICE_TYPE_B;
        sh.num_ref_idx_active[0] = sh.num_ref_idx_active[1] = 2;
        cu.pu.merge_gpm_flag = !i || i % 3 == 0;
        cu.pu.mi.num_sb_x = cu.pu.mi.num_sb_y = 2;
        cu.pu.inter_affine_flag = i % 3 == 2;
        cu.pu.dmvr_flag = i % 4 == 1;
        if (i) {
            cu.x0 = i % 8 * 4;
            cu.y0 = i % 30 * 4;
            cu.cb_height = 8 << (i % 3);
            tail = cu;
            tail.y0 += 40;
            if (i % 7 == 0) tail.tree_type = DUAL_TREE_CHROMA;
            if (i % 5 == 0) tail.pred_mode = MODE_PLT;
            if (i % 4 == 0) tail.pred_mode = MODE_INTRA;
            cu.next = &tail;
        }
        for (int side = 0; side < 2; side++) {
            MvField *field = &cu.pu.gpm_mv[side];
            int list = i ? (side + i) & 1 : 0;
            field->pred_flag = 1 << list;
            field->ref_idx[list] = i % 2;
            field->mv[list].y = i ? i * (side + 5) % 705 - 351 : 0;
            tail.pu.gpm_mv[side] = *field;
            for (int j = 0; j < 2; j++) {
                VVCFrame *ref = &reference[side][j];
                ref->sps = &sps;
                ref->pps = &ref_pps;
                ref->poc = 10 + side * 2 + j;
                ref->scaling_win.top_offset = i ? ((i + j) * 7 % 89) - 44 : -64;
                lists[side].refs[j] = (VVCRefPic){
                    .ref = i && i % 11 == 0 && side ? NULL : ref, .is_scaled = scaled,
                    .scale = { 16384, i ? 2048 + (i * 997 + j * 443) % 30721 : 32768 },
                };
            }
        }
        if (!cu.pu.merge_gpm_flag) {
            for (int j = 0; j < FF_ARRAY_ELEMS(motion); j++) {
                MvField *f = &motion[j];
                f->pred_flag = (i + j) % 4;
                for (int side = 0; side < 2; side++) {
                    f->ref_idx[side] = (i + j + side) & 1;
                    f->mv[side].y = (i + j) * (side + 7) % 637 - 318;
                }
            }
        }
        memset(&ctu, 0x7f, sizeof(ctu));
        ctu.max_y_idx[0] = 6;
        ctu.max_y_idx[1] = 8;
        ctu_get_pred(&lc, 0);
        printf("%d %c dmvr=%d cursors=%d,%d", i, scaled ? 'S' : 'U',
               ctu.has_dmvr, ctu.max_y_idx[0], ctu.max_y_idx[1]);
        if (!i)
            printf(" copied=%d", probe_copied_row(&lc, &fc, &lists[0].refs[0],
                   &cu.pu.gpm_mv[0].mv[0], cu.y0, cu.cb_height));
        probe_schedule(&fc, &sc);
    }
    return 0;
}
