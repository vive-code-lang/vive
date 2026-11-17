/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stddef.h>
#include "vive_vvc_ctu_filters.h"

static VVCLocalContext *vcf(uint64_t job) { return (VVCLocalContext *)(uintptr_t)job; }

bool ff_vive_vcf_sao_merge(uint64_t j, uint64_t *value)
{
    *value = ff_vvc_sao_merge_flag_decode(vcf(j));
    return true;
}

bool ff_vive_vcf_sao_type(uint64_t j, uint64_t *value)
{
    *value = ff_vvc_sao_type_idx_decode(vcf(j));
    return true;
}

bool ff_vive_vcf_sao_abs(uint64_t j, uint64_t *value)
{
    *value = ff_vvc_sao_offset_abs_decode(vcf(j));
    return true;
}

bool ff_vive_vcf_sao_sign(uint64_t j, uint64_t *value)
{
    *value = ff_vvc_sao_offset_sign_decode(vcf(j));
    return true;
}

bool ff_vive_vcf_sao_band(uint64_t j, uint64_t *value)
{
    *value = ff_vvc_sao_band_position_decode(vcf(j));
    return true;
}

bool ff_vive_vcf_sao_edge(uint64_t j, uint64_t *value)
{
    *value = ff_vvc_sao_eo_class_decode(vcf(j));
    return true;
}

bool ff_vive_vcf_alf_flag(uint64_t j, uint64_t x, uint64_t y, uint64_t c, uint64_t *value)
{
    *value = ff_vvc_alf_ctb_flag(vcf(j), x, y, c);
    return true;
}

bool ff_vive_vcf_alf_aps(uint64_t j, uint64_t *value)
{
    *value = ff_vvc_alf_use_aps_flag(vcf(j));
    return true;
}

bool ff_vive_vcf_alf_prev(uint64_t j, uint64_t *value)
{
    *value = ff_vvc_alf_luma_prev_filter_idx(vcf(j));
    return true;
}

bool ff_vive_vcf_alf_fixed(uint64_t j, uint64_t *value)
{
    *value = ff_vvc_alf_luma_fixed_filter_idx(vcf(j));
    return true;
}

bool ff_vive_vcf_alf_chroma_count(uint64_t j, uint64_t *n)
{
    const VVCLocalContext *lc = vcf(j);
    *n = lc->fc->ps.alf_list[lc->sc->sh.r->sh_alf_aps_id_chroma]->num_chroma_filters;
    return true;
}

bool ff_vive_vcf_alf_alt(uint64_t j, uint64_t c, uint64_t n, uint64_t *value)
{
    *value = ff_vvc_alf_ctb_filter_alt_idx(vcf(j), c, n);
    return true;
}

bool ff_vive_vcf_alf_cross_count(uint64_t j, uint64_t c, uint64_t *n)
{
    const VVCLocalContext *lc = vcf(j);
    const H266RawSliceHeader *sh = lc->sc->sh.r;
    const uint8_t ids[] = { sh->sh_alf_cc_cb_aps_id, sh->sh_alf_cc_cr_aps_id };
    *n = lc->fc->ps.alf_list[ids[c]]->num_cc_filters[c];
    return true;
}

bool ff_vive_vcf_alf_cc(uint64_t j, uint64_t rx, uint64_t ry, uint64_t c, uint64_t n, uint64_t *id)
{
    *id = ff_vvc_alf_ctb_cc_idc(vcf(j), rx, ry, c, n);
    return true;
}

static void hls_sao(VVCLocalContext *lc, const int rx, const int ry)
{
    VVCFrameContext *fc = lc->fc;
    const VVCSPS *sps = fc->ps.sps;
    const H266RawSliceHeader *sh = lc->sc->sh.r;
    const int stride = fc->ps.pps->ctb_width;
    SAOParams *current = fc->tab.sao + ry * stride + rx;
    uint64_t source;
    const ptrdiff_t back[] = { 0, 1, stride };
    av_assert0(vive_vvc_ctu_sao_source((uintptr_t)lc, rx, ry, lc->ctb_left_flag, lc->ctb_up_flag,
                                      sh->sh_sao_luma_used_flag, sh->sh_sao_chroma_used_flag, &source));
    av_assert0(vive_vvc_ctu_sao_params((uintptr_t)lc, (uint8_t *)current, sizeof(*current),
              (const uint8_t *)(current - back[source]), (source != 0) * sizeof(*current),
              sh->sh_sao_luma_used_flag, sh->sh_sao_chroma_used_flag, sps->r->sps_chroma_format_idc,
              sps->bit_depth, HAVE_BIGENDIAN, offsetof(SAOParams, offset_abs), offsetof(SAOParams, offset_sign),
              offsetof(SAOParams, band_position), offsetof(SAOParams, eo_class), offsetof(SAOParams, offset_val),
              offsetof(SAOParams, type_idx)));
}

static void alf_params(VVCLocalContext *lc, const int rx, const int ry)
{
    VVCFrameContext *fc = lc->fc;
    ALFParams *p = &CTB(fc->tab.alf, rx, ry);
    const H266RawSliceHeader *sh = lc->sc->sh.r;
    av_assert0(vive_vvc_ctu_alf_params((uintptr_t)lc, (uint8_t *)p, sizeof(*p), rx, ry,
              sh->sh_alf_enabled_flag, sh->sh_num_alf_aps_ids_luma, sh->sh_alf_cb_enabled_flag, sh->sh_alf_cr_enabled_flag,
              fc->ps.sps->r->sps_ccalf_enabled_flag, sh->sh_alf_cc_cb_enabled_flag, sh->sh_alf_cc_cr_enabled_flag,
              offsetof(ALFParams, ctb_flag), offsetof(ALFParams, ctb_filt_set_idx_y),
              offsetof(ALFParams, alf_ctb_filter_alt_idx), offsetof(ALFParams, ctb_cc_idc)));
}

static void deblock_params(VVCLocalContext *lc, const int rx, const int ry)
{
    VVCFrameContext *fc = lc->fc;
    DBParams *p = &CTB(fc->tab.deblock, rx, ry);
    av_assert0(vive_vvc_ctu_bind_deblock((uint8_t *)p, sizeof(*p), (const uint8_t *)&lc->sc->sh.deblock,
                                        sizeof(lc->sc->sh.deblock)));
}
