/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CABAC_PREDICTION_H
#define VIVE_VVC_CABAC_PREDICTION_H
#include "vvc_bin_abi.h"

bool ff_vcp_neighbors(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vcp_luma_cell(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vcp_luma_at(uint64_t, uint64_t, uint64_t *);
bool vive_vcp_mip_maximum(uint64_t, uint64_t, uint64_t *);
#define VCP_ARG uint64_t
#define VCP_ROOT(name, ...) bool vive_vcp_##name(__VA_ARGS__, uint64_t *);
#define VCP0(name) VCP_ROOT(name, VCP_ARG)
#define VCP1(name) VCP_ROOT(name, VCP_ARG, VCP_ARG)
#define VCP2(name) VCP_ROOT(name, VCP_ARG, VCP_ARG, VCP_ARG)
#define VCP3(name) VCP_ROOT(name, VCP_ARG, VCP_ARG, VCP_ARG, VCP_ARG)
VCP0(pred_mode_plt_flag)
VCP0(intra_bdpcm_luma_flag)
VCP0(intra_bdpcm_luma_dir_flag)
VCP0(intra_bdpcm_chroma_flag)
VCP0(intra_bdpcm_chroma_dir_flag)
VCP0(intra_subpartitions_mode_flag)
VCP0(intra_luma_mpm_flag)
VCP0(cclm_mode_flag)
VCP0(palette_transpose_flag)
VCP0(copy_above_palette_indices_flag)
VCP0(general_merge_flag)
VCP0(mmvd_merge_flag)
VCP0(mmvd_cand_flag)
VCP0(ciip_flag)
VCP0(cu_affine_type_flag)
VCP0(sym_mvd_flag)
VCP0(abs_mvd_greater0_flag)
VCP0(abs_mvd_greater1_flag)
VCP0(mvp_lx_flag)
VCP0(bypass_flag)
VCP1(pred_mode_flag)
VCP1(pred_mode_ibc_flag)
VCP1(cu_skip_flag)
VCP3(intra_mip_flag)
VCP2(intra_mip_mode)
VCP0(intra_luma_ref_idx)
VCP1(isp_split_type)
VCP1(intra_luma_not_planar_flag)
VCP0(intra_luma_mpm_idx)
VCP0(intra_luma_mpm_remainder)
VCP0(cclm_mode_idx)
VCP0(intra_chroma_pred_mode)
VCP1(palette_count)
VCP1(new_palette_entries)
VCP3(run_copy_flag)
VCP2(palette_idx_idc)
VCP1(palette_escape_val)
VCP2(merge_subblock_flag)
VCP2(inter_affine_flag)
VCP1(merge_subblock_idx)
VCP1(regular_merge_flag)
bool vive_vcp_mmvd_offset_coding(uint64_t, uint64_t, uint64_t *, uint64_t *);
VCP_ROOT(merge_idx, VCP_ARG, VCP_ARG, VCP_ARG, VCP_ARG, VCP_ARG)
VCP0(merge_gpm_partition_idx)
VCP2(merge_gpm_idx)
VCP3(pred_flag)
VCP1(ref_idx_lx)
VCP0(abs_mvd_minus2)
VCP3(amvr_shift)
VCP1(bcw_idx)
#undef VCP_ARG
#undef VCP_ROOT
#undef VCP0
#undef VCP1
#undef VCP2
#undef VCP3
#endif
