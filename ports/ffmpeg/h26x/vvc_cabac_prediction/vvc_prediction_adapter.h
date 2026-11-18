/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_cabac_prediction.h>
#include <vvc_bin_adapter.h>

bool ff_vcp_neighbors(uint64_t local, uint64_t table, uint64_t *left, uint64_t *top)
{
    VVCLocalContext *lc = (VVCLocalContext *)(uintptr_t)local;
    const uint8_t *p = (const uint8_t *)(uintptr_t)table;
    uint8_t a = 0, b = 0;
    get_left_top(lc, &a, &b, lc->cu->x0, lc->cu->y0, p, p);
    *left = a;
    *top = b;
    return true;
}

bool ff_vcp_luma_cell(uint64_t local, uint64_t *x, uint64_t *y, uint64_t *shift, uint64_t *stride)
{
    VVCLocalContext *lc = (VVCLocalContext *)(uintptr_t)local;
    *x = lc->cu->x0;
    *y = lc->cu->y0;
    *shift = lc->fc->ps.sps->min_cb_log2_size_y;
    *stride = lc->fc->ps.pps->min_cb_width;
    return true;
}

bool ff_vcp_luma_at(uint64_t local, uint64_t index, uint64_t *mode)
{
    VVCLocalContext *lc = (VVCLocalContext *)(uintptr_t)local;
    *mode = lc->fc->tab.cpm[0][index];
    return true;
}

#define VCP_READ(worker, ...) \
    uint64_t value; \
    vive_vcp_##worker(__VA_ARGS__, &value); \
    return (int)(int64_t)value
#define VCP_LOCAL (uintptr_t)lc
#define VCP_CPM(index) (uintptr_t)lc->fc->tab.cpm[index]
#define VCP_GEOMETRY lc->cu->cb_width, lc->cu->cb_height
#define VCP0(type, name, worker) \
    type ff_vvc_##name(VVCLocalContext *lc) { VCP_READ(worker, VCP_LOCAL); }
#define VCP1(type, name, worker, argtype, arg) \
    type ff_vvc_##name(VVCLocalContext *lc, argtype arg) { VCP_READ(worker, VCP_LOCAL, arg); }

int ff_vvc_pred_mode_flag(VVCLocalContext *lc, int is_chroma)
{ VCP_READ(pred_mode_flag, VCP_LOCAL, VCP_CPM(is_chroma)); }
VCP0(int, pred_mode_plt_flag, pred_mode_plt_flag)
VCP0(int, intra_bdpcm_luma_flag, intra_bdpcm_luma_flag)
VCP0(int, intra_bdpcm_luma_dir_flag, intra_bdpcm_luma_dir_flag)
VCP0(int, intra_bdpcm_chroma_flag, intra_bdpcm_chroma_flag)
VCP0(int, intra_bdpcm_chroma_dir_flag, intra_bdpcm_chroma_dir_flag)
int ff_vvc_cu_skip_flag(VVCLocalContext *lc, const uint8_t *flags)
{ VCP_READ(cu_skip_flag, VCP_LOCAL, (uintptr_t)flags); }
int ff_vvc_pred_mode_ibc_flag(VVCLocalContext *lc, int is_chroma)
{ VCP_READ(pred_mode_ibc_flag, VCP_LOCAL, VCP_CPM(is_chroma)); }
int ff_vvc_intra_mip_flag(VVCLocalContext *lc, const uint8_t *flags)
{ VCP_READ(intra_mip_flag, VCP_LOCAL, (uintptr_t)flags, VCP_GEOMETRY); }
VCP0(int, intra_mip_transposed_flag, bypass_flag)
int ff_vvc_intra_mip_mode(VVCLocalContext *lc)
{ VCP_READ(intra_mip_mode, VCP_LOCAL, VCP_GEOMETRY); }
VCP0(int, intra_luma_ref_idx, intra_luma_ref_idx)
VCP0(int, intra_subpartitions_mode_flag, intra_subpartitions_mode_flag)
VCP1(enum IspType, isp_split_type, isp_split_type, int, split)
VCP0(int, intra_luma_mpm_flag, intra_luma_mpm_flag)
VCP1(int, intra_luma_not_planar_flag, intra_luma_not_planar_flag, int, split)
VCP0(int, intra_luma_mpm_idx, intra_luma_mpm_idx)
VCP0(int, intra_luma_mpm_remainder, intra_luma_mpm_remainder)
VCP0(int, cclm_mode_flag, cclm_mode_flag)
VCP0(int, cclm_mode_idx, cclm_mode_idx)
VCP0(int, intra_chroma_pred_mode, intra_chroma_pred_mode)
VCP1(int, palette_predictor_run, palette_count, int, maximum)
VCP1(int, num_signalled_palette_entries, palette_count, int, maximum)
VCP1(int, new_palette_entries, new_palette_entries, int, depth)
VCP0(bool, palette_escape_val_present_flag, bypass_flag)
VCP0(bool, palette_transpose_flag, palette_transpose_flag)
bool ff_vvc_run_copy_flag(VVCLocalContext *lc, int prev_type, int prev, int pos)
{ VCP_READ(run_copy_flag, VCP_LOCAL, prev_type, prev, pos); }
VCP0(bool, copy_above_palette_indices_flag, copy_above_palette_indices_flag)
int ff_vvc_palette_idx_idc(VVCLocalContext *lc, int max_index, bool adjust)
{ VCP_READ(palette_idx_idc, VCP_LOCAL, max_index, adjust); }
VCP1(int, palette_escape_val, palette_escape_val, int, maximum)
VCP0(int, general_merge_flag, general_merge_flag)
int ff_vvc_merge_subblock_flag(VVCLocalContext *lc)
{ VCP_READ(merge_subblock_flag, VCP_LOCAL, (uintptr_t)lc->fc->tab.msf, (uintptr_t)lc->fc->tab.iaf); }
VCP1(int, merge_subblock_idx, merge_subblock_idx, int, count)
VCP1(int, regular_merge_flag, regular_merge_flag, int, skip)
VCP0(int, mmvd_merge_flag, mmvd_merge_flag)
VCP0(int, mmvd_cand_flag, mmvd_cand_flag)

void ff_vvc_mmvd_offset_coding(VVCLocalContext *lc, Mv *offset, int fullpel)
{
    uint64_t x, y;
    vive_vcp_mmvd_offset_coding(VCP_LOCAL, fullpel, &x, &y);
    offset->x = (int)(int64_t)x;
    offset->y = (int)(int64_t)y;
}
int ff_vvc_merge_idx(VVCLocalContext *lc)
{
    const VVCSPS *sps = lc->fc->ps.sps;
    VCP_READ(merge_idx, VCP_LOCAL, lc->cu->tree_type, lc->cu->pred_mode,
             sps->max_num_ibc_merge_cand, sps->max_num_merge_cand);
}
VCP0(int, merge_gpm_partition_idx, merge_gpm_partition_idx)
int ff_vvc_merge_gpm_idx(VVCLocalContext *lc, int idx)
{ VCP_READ(merge_gpm_idx, VCP_LOCAL, lc->fc->ps.sps->max_num_gpm_merge_cand, idx); }
VCP0(int, ciip_flag, ciip_flag)
PredFlag ff_vvc_pred_flag(VVCLocalContext *lc, int is_b)
{ VCP_READ(pred_flag, VCP_LOCAL, is_b, VCP_GEOMETRY); }
int ff_vvc_inter_affine_flag(VVCLocalContext *lc)
{ VCP_READ(inter_affine_flag, VCP_LOCAL, (uintptr_t)lc->fc->tab.msf, (uintptr_t)lc->fc->tab.iaf); }
VCP0(int, cu_affine_type_flag, cu_affine_type_flag)
VCP0(int, sym_mvd_flag, sym_mvd_flag)
VCP1(int, ref_idx_lx, ref_idx_lx, uint8_t, refs)
VCP0(int, abs_mvd_greater0_flag, abs_mvd_greater0_flag)
VCP0(int, abs_mvd_greater1_flag, abs_mvd_greater1_flag)
VCP0(int, abs_mvd_minus2, abs_mvd_minus2)
VCP0(int, mvd_sign_flag, bypass_flag)
VCP0(int, mvp_lx_flag, mvp_lx_flag)
int ff_vvc_amvr_shift(VVCLocalContext *lc, int affine, PredMode mode, int present)
{ VCP_READ(amvr_shift, VCP_LOCAL, affine, mode, present); }
VCP1(int, bcw_idx, bcw_idx, int, no_backward)
#undef VCP0
#undef VCP1
#undef VCP_GEOMETRY
#undef VCP_CPM
#undef VCP_LOCAL
#undef VCP_READ
