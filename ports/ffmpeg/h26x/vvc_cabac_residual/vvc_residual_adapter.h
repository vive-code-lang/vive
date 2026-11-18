/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_residual.h>
#include <vvc_bin_adapter.h>

int ff_vvc_residual_coding(VVCLocalContext *lc, TransformBlock *tb)
{
    const VVCSPS *sps = lc->fc->ps.sps;
    const H266RawSliceHeader *sh = lc->sc->sh.r;
    uint64_t zw, zh, gw, gh, stat, left, top, right, bottom, clear;
    /* Headers and scan tables, then three byte planes and one 32-bit level
     * plane for the largest transform supported by the decoder ABI. */
    uint8_t work[672 + 64 * 64 * (3 + 4)];
    unsigned flags = (!!tb->ts) | ((!!sh->sh_ts_residual_coding_disabled_flag) << 1)
        | ((!!sps->r->sps_mts_enabled_flag) << 2) | ((!!lc->cu->sbt_flag) << 3)
        | ((!!sps->r->sps_persistent_rice_adaptation_enabled_flag) << 4)
        | ((!!sps->r->sps_rrc_rice_extension_flag) << 5) | ((!!IS_I(sh)) << 6)
        | ((!!sh->sh_dep_quant_used_flag) << 7) | ((!!sh->sh_sign_data_hiding_used_flag) << 8)
        | ((!!sh->sh_reverse_last_sig_coeff_flag) << 9) | ((!!lc->cu->bdpcm_flag[tb->c_idx]) << 10)
        | (HAVE_BIGENDIAN << 11);
    vive_vcr_geometry(tb->log2_tb_width, tb->log2_tb_height, tb->c_idx, flags, &zw, &zh, &gw, &gh);
    if (!vive_vcr_decode((uintptr_t)lc, work, sizeof(work), (uint8_t *)tb->coeffs,
                         tb->tb_width * tb->tb_height * sizeof(*tb->coeffs), tb->tb_width, tb->tb_height,
                         tb->log2_tb_width, tb->log2_tb_height, tb->c_idx, flags, sps->log2_transform_range,
                         sh->sh_ts_residual_coding_rice_idx_minus1 + 1, sps->bit_depth,
                         lc->ep->stat_coeff[tb->c_idx], zw, zh, gw, gh, tb->min_scan_x, tb->min_scan_y,
                         tb->max_scan_x, tb->max_scan_y, &stat, &left, &top, &right, &bottom, &clear))
        return AVERROR_BUG;
    lc->ep->stat_coeff[tb->c_idx] = stat;
    tb->min_scan_x = (int32_t)left;
    tb->min_scan_y = (int32_t)top;
    tb->max_scan_x = (int32_t)right;
    tb->max_scan_y = (int32_t)bottom;
    if (clear & 1) lc->parse.lfnst_dc_only = 0;
    if (clear & 2) lc->parse.lfnst_zero_out_sig_coeff_flag = 0;
    if (clear & 4) lc->parse.mts_dc_only = 0;
    if (clear & 8) lc->parse.mts_zero_out_sig_coeff_flag = 0;
    return 0;
}

int ff_vvc_tu_joint_cbcr_residual_flag(VVCLocalContext *lc, const int cb, const int cr)
{
    uint64_t v;
    vive_vcr_joint((uintptr_t)lc, cb, cr, &v);
    return v;
}

int ff_vvc_transform_skip_flag(VVCLocalContext *lc, const int inc)
{
    uint64_t v;
    vive_vcr_skip_flag((uintptr_t)lc, inc, &v);
    return v;
}

#define VCR_FLAG(name, root) int ff_vvc_##name(VVCLocalContext *lc) { \
    uint64_t v; vive_vcr_##root##_flag((uintptr_t)lc, &v); return v; }
VCR_FLAG(cu_coded_flag, coded)
VCR_FLAG(sbt_quad_flag, quad)
VCR_FLAG(sbt_pos_flag, pos)
#undef VCR_FLAG

int ff_vvc_sbt_flag(VVCLocalContext *lc)
{
    uint64_t v;
    vive_vcr_sbt((uintptr_t)lc, lc->cu->cb_width, lc->cu->cb_height, &v);
    return v;
}

int ff_vvc_sbt_horizontal_flag(VVCLocalContext *lc)
{
    uint64_t v;
    vive_vcr_horizontal((uintptr_t)lc, lc->cu->cb_width, lc->cu->cb_height, &v);
    return v;
}

int ff_vvc_lfnst_idx(VVCLocalContext *lc, const int inc)
{
    uint64_t v;
    vive_vcr_lfnst((uintptr_t)lc, inc, &v);
    return v;
}

int ff_vvc_mts_idx(VVCLocalContext *lc)
{
    uint64_t v;
    vive_vcr_mts((uintptr_t)lc, &v);
    return v;
}

#define VCR_END(name) int ff_vvc_##name(VVCLocalContext *lc) { \
    uint64_t v; vive_vcr_end((uintptr_t)lc, &v); return v; }
VCR_END(end_of_slice_flag_decode)
VCR_END(end_of_tile_one_bit)
VCR_END(end_of_subset_one_bit)
#undef VCR_END
