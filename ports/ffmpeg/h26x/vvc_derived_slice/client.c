/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/refstruct.h"
#include "libavcodec/cbs.h"
#include "libavcodec/vvc/ps.h"

__typeof__(ff_vvc_decode_sh) stock_ff_vvc_decode_sh;
static VVCFrameParamSets fps;
static VVCSPS sps;
static VVCPPS pps;
static H266RawSPS raw_sps;
static H266RawPPS raw_pps;
static H266RawPictureHeader ph;
static VVCALF alf;
static int released;
static void release_header(AVRefStructOpaque opaque, void *obj) { released++; }

static void grids(void)
{
    static uint32_t raster[35];
    static uint16_t cols[] = { 0, 3, 7 }, rows[] = { 0, 2, 5 };
    static uint16_t col_owner[] = { 0, 0, 0, 3, 3, 3, 3, 7 };
    static uint16_t row_owner[] = { 0, 0, 2, 2, 2, 5 };
    pps.r = &raw_pps; sps.r = &raw_sps; fps.ph.r = &ph;
    pps.ctb_width = 7; pps.ctb_height = 5; pps.ctb_count = 35;
    pps.col_bd = cols; pps.row_bd = rows;
    pps.ctb_to_col_bd = col_owner; pps.ctb_to_row_bd = row_owner; pps.ctb_addr_in_slice = raster;
    raw_pps.num_tile_columns = raw_pps.num_tile_rows = 2; raw_pps.num_tiles_in_pic = 4;
    raw_pps.num_slices_in_subpic[0] = raw_pps.num_slices_in_subpic[1] = 2;
    unsigned at = 0;
    for (int ty = 0; ty < 2; ty++) for (int tx = 0; tx < 2; tx++) {
        int tile = ty*2 + tx;
        pps.slice_start_offset[tile] = at;
        raw_pps.col_width_val[tx] = cols[tx+1] - cols[tx];
        raw_pps.row_height_val[ty] = rows[ty+1] - rows[ty];
        for (int y = rows[ty]; y < rows[ty+1]; y++)
            for (int x = cols[tx]; x < cols[tx+1]; x++) raster[at++] = y*7+x;
        pps.num_ctus_in_slice[tile] = at - pps.slice_start_offset[tile];
    }
}

static void syntax(H266RawSliceHeader *r, unsigned seed, int missing)
{
    raw_pps.pps_rect_slice_flag = seed & 1;
    r->curr_subpic_idx = (seed / 2) % 2;
    if (raw_pps.pps_rect_slice_flag) {
        r->sh_slice_address = (seed / 3) % 2;
    } else {
        r->sh_slice_address = (seed / 3) % 4;
        r->sh_num_tiles_in_slice_minus1 = (seed / 5) % (4-r->sh_slice_address);
    }
    r->sh_alf_enabled_flag = (seed % 7) != 0;
    r->sh_num_alf_aps_ids_luma = seed % 3;
    r->sh_alf_aps_id_luma[0] = 0; r->sh_alf_aps_id_luma[1] = 1;
    r->sh_alf_cb_enabled_flag = seed & 1; r->sh_alf_cr_enabled_flag = !!(seed & 2);
    r->sh_alf_aps_id_chroma = 2; r->sh_alf_cc_cb_aps_id = 3; r->sh_alf_cc_cr_aps_id = 4;
    r->sh_alf_cc_cb_enabled_flag = !!(seed & 4); r->sh_alf_cc_cr_enabled_flag = !!(seed & 8);
    raw_sps.sps_ccalf_enabled_flag = !!(seed & 16);
    for (int i = 0; i < VVC_MAX_ALF_COUNT; i++) fps.alf_list[i] = i == missing ? NULL : &alf;
    raw_sps.sps_entry_point_offsets_present_flag = !!(seed & 4);
    raw_sps.sps_entropy_coding_sync_enabled_flag = !!(seed & 8);
    r->sh_slice_type = seed % 3;
    raw_pps.pps_wp_info_in_ph_flag = !!(seed & 2);
    raw_pps.pps_weighted_pred_flag = seed & 1; raw_pps.pps_weighted_bipred_flag = !!(seed & 4);
    H266RawPredWeightTable *weights = &r->sh_pred_weight_table;
    weights->luma_log2_weight_denom = 3;
    weights->delta_chroma_log2_weight_denom = ((int)(seed % 5)) - 2;
#define LIST(n) do {                                                              \
    weights->num_weights_l##n = 4;                                                \
    for (int i = 0; i < 4; i++) {                                                 \
        weights->luma_weight_l##n##_flag[i] = (i+n+seed)&1;                       \
        weights->chroma_weight_l##n##_flag[i] = (i+n+seed/2)&1;                   \
        weights->delta_luma_weight_l##n[i] = ((int)(seed + 3*i + n) % 19)-9;      \
        weights->luma_offset_l##n[i] = ((int)(seed + 7*i + n) % 61)-30;           \
        for (int c = 0; c < 2; c++) {                                             \
            weights->delta_chroma_weight_l##n[i][c] = (i+c+n)*3-7;                \
            weights->delta_chroma_offset_l##n[i][c] = ((int)seed+23*i+7*c)%251-120;\
        }                                                                         \
    }                                                                             \
} while (0)
    LIST(0); LIST(1);
#undef LIST
    raw_pps.pps_init_qp_minus26 = ((int)seed % 33)-16;
    raw_pps.pps_qp_delta_info_in_ph_flag = !!(seed & 16);
    ph.ph_qp_delta = ((int)seed % 11)-5; r->sh_qp_delta = ((int)seed % 13)-6;
    r->sh_deblocking_filter_disabled_flag = !!(seed & 8);
    r->sh_luma_beta_offset_div2 = -1; r->sh_luma_tc_offset_div2 = 4;
    r->sh_cb_beta_offset_div2 = 5; r->sh_cb_tc_offset_div2 = -3;
    r->sh_cr_beta_offset_div2 = -4; r->sh_cr_tc_offset_div2 = 2;
    raw_sps.sps_log2_min_luma_coding_block_size_minus2 = seed % 3;
#define PART(kind, offset) do {                                                   \
    ph.ph_log2_diff_min_qt_min_cb_##kind = (seed+offset)%2;                       \
    ph.ph_log2_diff_max_bt_min_qt_##kind = (seed/3+offset)%3;                     \
    ph.ph_log2_diff_max_tt_min_qt_##kind = (seed/5+offset)%2;                     \
    ph.ph_max_mtt_hierarchy_depth_##kind = (seed/7+offset)%4;                     \
} while (0)
    PART(intra_slice_luma,0); PART(intra_slice_chroma,1); PART(inter_slice,2);
#undef PART
    ph.ph_cu_qp_delta_subdiv_intra_slice = 2; ph.ph_cu_chroma_qp_offset_subdiv_intra_slice = 3;
    ph.ph_cu_qp_delta_subdiv_inter_slice = 1; ph.ph_cu_chroma_qp_offset_subdiv_inter_slice = 4;
}

int main(void)
{
    static VVCSH a, b;
    memset(&a, 0x79, sizeof(a)); a.r = NULL; b = a;
    grids();
    unsigned accepted = 0, refused = 0, absent = 0;
    for (int seed = 0; seed < 192; seed++) for (int missing = -1; missing <= 4; missing++) {
        H266RawSliceHeader *raw = av_refstruct_alloc_ext(sizeof(*raw),0,NULL,release_header);
        av_assert0(raw);
        fps.sps = seed % 31 == 0 && missing == 2 ? NULL : &sps;
        fps.pps = seed % 37 == 0 && missing == 4 ? NULL : &pps;
        syntax(raw,seed,missing);
        int pic_slice = raw->sh_slice_address + 2*raw->curr_subpic_idx;
        uint16_t save = 0;
        int zero_ctus = raw_pps.pps_rect_slice_flag && seed % 11 == 1;
        if (zero_ctus) {
            save = pps.num_ctus_in_slice[pic_slice];
            pps.num_ctus_in_slice[pic_slice] = 0;
        }
        const CodedBitstreamUnit unit = { .content_ref = raw };
        int x = stock_ff_vvc_decode_sh(&a,&fps,&unit);
        int y = ff_vvc_decode_sh(&b,&fps,&unit);
        if (x != y || memcmp(&a,&b,sizeof(a))) {
            fprintf(stderr, "SH seed %d missing %d: return %d/%d, CTUs %u/%u, QP %d/%d\n",
                    seed,missing,x,y,a.num_ctus_in_curr_slice,b.num_ctus_in_curr_slice,a.slice_qp_y,b.slice_qp_y);
            return 1;
        }
        if (!fps.sps || !fps.pps) absent++;
        if (x < 0) refused++; else accepted++;
        if (zero_ctus) pps.num_ctus_in_slice[pic_slice] = save;
        av_refstruct_unref(&raw);
    }
    av_refstruct_unref(&a.r); av_refstruct_unref(&b.r);
    av_assert0((unsigned)released == accepted + refused);
    printf("%u retained slice headers matched: %u accepted, %u refused (%u without frame parameters); all raw headers released\n",
           accepted + refused, accepted, refused, absent);
    return 0;
}
