/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/vvc/ctu.h"
#include "libavcodec/vvc/filter.h"

__typeof__(ff_vvc_deblock_bs) stock_ff_vvc_deblock_bs;
enum { PIXELS = 128, GRID = PIXELS / 4, CELLS = GRID * GRID };
typedef struct Maps {
    uint8_t bs[2][3][CELLS], left[2][CELLS], right[2][CELLS];
} Maps;
static Maps original, checked;
static VVCLocalContext lc;
static VVCFrameContext fc;
static VVCSPS sps;
static VVCPPS pps;
static H266RawSPS raw_sps;
static H266RawPPS raw_pps;
static H266RawSliceHeader raw_sh[2];
static SliceContext slices[2], *slice_ptrs[2];
static VVCFrame ref;
static RefPicListTab lists[2], *rpl_tab[16];
static uint16_t cols[5], rows[5];
static int16_t slice_idx[16];
static CodingUnit units[2], *at_ctb[16];
static TransformUnit tus[2][4];
static MvField fields[CELLS];
static uint8_t modes[2][CELLS], pcm[2][CELLS], coded[3][CELLS], joint[CELLS];
static uint8_t sizes[2][CELLS], subblocks[CELLS], affines[CELLS];
static uint32_t seed = 0xdb00465;
static uint32_t random_word(void)
{
    seed ^= seed << 13; seed ^= seed >> 17; return seed ^= seed << 5;
}

static void init(void)
{
    lc.fc = &fc; fc.ps.sps = &sps; sps.r = &raw_sps; fc.ps.pps = &pps; pps.r = &raw_pps;
    pps.height = pps.width = PIXELS;
    pps.min_pu_width = pps.min_pu_height = pps.min_tu_width = pps.min_tu_height = GRID;
    fc.ref = &ref; ref.rpl_tab = rpl_tab; fc.slices = slice_ptrs; fc.tab.slice_idx = slice_idx;
    pps.ctb_to_col_bd = cols; pps.ctb_to_row_bd = rows; fc.tab.cus = at_ctb;
    for (int i = 0; i < 2; i++) {
        slices[i].sh.r = &raw_sh[i]; raw_sh[i].curr_subpic_idx = i;
        slice_ptrs[i] = &slices[i]; slices[i].rpl = lists[i].refPicList;
        fc.tab.pcmf[i] = pcm[i]; fc.tab.cpm[i] = modes[i];
    }
    for (int c = 0; c < 3; c++) fc.tab.tu_coded_flag[c] = coded[c];
    fc.tab.tu_joint_cbcr_residual_flag = joint; fc.tab.mvf = fields;
    fc.tab.tb_height[LUMA] = sizes[0]; fc.tab.tb_width[LUMA] = sizes[1];
    fc.tab.msf = subblocks; fc.tab.iaf = affines;
}

static void setup(int n, int *rx, int *ry, int *rs)
{
    const int log = 5 + (n & 1), side = 1 << log, ctb_width = PIXELS / side;
    *rx = (n / 2) % ctb_width; *ry = (n / 8) % ctb_width; *rs = *ry * ctb_width + *rx;
    pps.ctb_width = pps.ctb_height = ctb_width; sps.ctb_log2_size_y = log; sps.ctb_size_y = side;
    sps.min_cb_log2_size_y = 2 + (n / 64) % 2;
    pps.min_cb_width = pps.min_cb_height = PIXELS >> sps.min_cb_log2_size_y;
    sps.hshift[CHROMA] = (n % 3) != 0; sps.vshift[CHROMA] = (n % 3) == 2;
    raw_sps.sps_virtual_boundaries_enabled_flag = !!(n & 32);
    fc.ps.ph.num_ver_vbs = fc.ps.ph.num_hor_vbs = 1;
    fc.ps.ph.vb_pos_x[0] = *rx * side + (n % 5) * 4;
    fc.ps.ph.vb_pos_y[0] = *ry * side + ((n / 3) % 5) * 4;
    raw_pps.pps_loop_filter_across_slices_enabled_flag = !!(n & 4);
    raw_pps.pps_loop_filter_across_tiles_enabled_flag = !!(n & 16);
    for (int i = 0; i <= ctb_width; i++) {
        cols[i] = (n & 64) ? i : 0; rows[i] = (n & 128) ? i : 0;
    }
    for (int i = 0; i < ctb_width * ctb_width; i++) {
        slice_idx[i] = (i + n / 64) % 2; rpl_tab[i] = &lists[slice_idx[i]];
        at_ctb[i] = NULL;
    }
    lc.sc = slice_ptrs[slice_idx[*rs]];
    for (int i = 0; i < 2; i++) {
        raw_sps.sps_subpic_ctu_top_left_x[i] = *rx;
        raw_sps.sps_subpic_ctu_top_left_y[i] = *ry;
        raw_sps.sps_loop_filter_across_subpic_enabled_flag[i] = (n >> (i + 2)) & 1;
        for (int l = 0; l < 2; l++) for (int r = 0; r < 4; r++)
            lists[i].refPicList[l].refs[r].poc = (n % 4 == 0) ? 3 : (n % 4 == 1) ? r : (r + l + i) % 4;
    }
    static const int predictions[] = { PF_L0, PF_L1, PF_BI, PF_INTRA, PF_IBC, PF_PLT };
    for (int i = 0; i < CELLS; i++) {
        for (int c = 0; c < 2; c++) {
            pcm[c][i] = !(random_word() & 7);
            modes[c][i] = (n % 4) ? MODE_INTER : random_word() % 5;
            sizes[c][i] = 4 << (random_word() % 5);
        }
        for (int c = 0; c < 3; c++) coded[c][i] = !(random_word() & 7);
        joint[i] = !(random_word() & 7); subblocks[i] = !(random_word() & 3); affines[i] = !(random_word() & 3);
        fields[i].pred_flag = predictions[random_word() % FF_ARRAY_ELEMS(predictions)];
        fields[i].ciip_flag = !(random_word() & 15);
        for (int l = 0; l < 2; l++) {
            fields[i].ref_idx[l] = random_word() % 4;
            fields[i].mv[l].x = (int)(random_word() % 17) - 8;
            fields[i].mv[l].y = (int)(random_word() % 17) - 8;
        }
    }
    memset(units, 0, sizeof(units)); memset(tus, 0, sizeof(tus));
    at_ctb[*rs] = units; units[0].next = units + 1;
    for (int i = 0; i < 2; i++) {
        CodingUnit *cu = units + i;
        cu->x0 = *rx * side; cu->y0 = *ry * side + i * (side / 2);
        cu->cb_width = side; cu->cb_height = side/2; cu->tus.head = tus[i];
        cu->pred_mode = (n % 5) ? MODE_INTER : random_word() % 5;
        cu->isp_split_type = (n / 4) % 3;
        cu->tree_type = n % 3;
        cu->bdpcm_flag[0] = !!(n & 4); cu->bdpcm_flag[1] = !!(n & 8);
        cu->pu.inter_affine_flag = !!(n & 32); cu->pu.merge_subblock_flag = !!(n & 2);
        int striped = n % 3 == 0, offset = 0;
        for (int j = 0; j < 4; j++) {
            TransformUnit *t = &tus[i][j];
            t->x0 = cu->x0 + (striped ? offset : (j & 1) * (side / 2));
            t->y0 = cu->y0 + (striped ? 0 : (j >> 1) * (side / 4));
            t->width = striped ? (side / 8) << (j > 0 ? j - 1 : 0) : side / 2;
            t->height = striped ? side / 2 : side / 4;
            offset += t->width;
            t->avail[LUMA] = cu->tree_type != DUAL_TREE_CHROMA; t->avail[CHROMA] = cu->tree_type != DUAL_TREE_LUMA;
            for (int c = 0; c < 3; c++) t->coded_flag[c] = !(random_word() & 7);
            t->joint_cbcr_residual_flag = !(random_word() & 7); t->next = j != 3 ? t+1 : NULL;
        }
    }
}

static void bind_maps(Maps *maps)
{
    for (int axis = 0; axis < 2; axis++) {
        for (int c = 0; c < 3; c++) fc.tab.bs[axis][c] = maps->bs[axis][c];
        fc.tab.max_len_p[axis] = maps->left[axis]; fc.tab.max_len_q[axis] = maps->right[axis];
    }
}

#include "planes.h"

static void select_output(Maps *maps)
{
    memset(maps, 0xa5, sizeof(*maps));
    bind_maps(maps);
}

int main(void)
{
    unsigned written = 0;
    uint64_t changed = 0;
    init();
    init_pixels();
    for (int n = 0; n < 2048; n++) {
        int rx, ry, rs;
        setup(n, &rx, &ry, &rs);
        select_output(&original); stock_ff_vvc_deblock_bs(&lc, rx, ry, rs);
        select_output(&checked); ff_vvc_deblock_bs(&lc, rx, ry, rs);
        for (unsigned i = 0; i < sizeof(Maps); i++) {
            uint8_t a = ((uint8_t *)&original)[i], b = ((uint8_t *)&checked)[i];
            if (a != b) {
                fprintf(stderr, "case %d map %u cell %u: stock %u checked %u\n", n, i/CELLS, i%CELLS, a, b);
                return 1;
            }
            written += a != 0xa5;
        }
        if (pixels(n, rx, ry, rs, &changed)) return 1;
    }
    printf("2048 CTUs, 20480 complete strength/extent maps, %u written entries matched\n", written);
    printf("6144 guarded image planes matched after both filter directions, %" PRIu64 " bytes changed\n", changed);
    return 0;
}
