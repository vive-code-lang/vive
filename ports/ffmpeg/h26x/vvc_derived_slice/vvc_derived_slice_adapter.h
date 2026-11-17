/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_derived_slice.h"
typedef struct VVCSliceDerivation {
    VVCSH *sh;
    const VVCFrameParamSets *fps;
    const CodedBitstreamUnit *unit;
} VVCSliceDerivation;
static av_always_inline VVCSliceDerivation *vsh(uint64_t job)
{
    return (VVCSliceDerivation *)(uintptr_t)job;
}

bool ff_vive_vsh_retain(uint64_t job)
{
    VVCSliceDerivation *s = vsh(job);
    av_refstruct_replace(&s->sh->r, s->unit->content_ref);
    return true;
}

bool ff_vive_vsh_map_parameters(uint64_t job, uint64_t *rect, uint64_t *address, uint64_t *subpic, uint64_t *more, uint64_t *columns, uint64_t *width)
{
    const VVCPPS *p = vsh(job)->fps->pps;
    const H266RawSliceHeader *r = vsh(job)->sh->r;
    *rect = p->r->pps_rect_slice_flag;
    *address = r->sh_slice_address;
    *subpic = r->curr_subpic_idx;
    *more = r->sh_num_tiles_in_slice_minus1;
    *columns = p->r->num_tile_columns;
    *width = p->ctb_width;
    return true;
}

bool ff_vive_vsh_subpicture(uint64_t job, uint64_t i, uint64_t *count)
{
    const VVCPPS *p = vsh(job)->fps->pps;
    *count = p->r->num_slices_in_subpic[i];
    return true;
}

bool ff_vive_vsh_rect(uint64_t job, uint64_t i, uint64_t *offset, uint64_t *count)
{
    const VVCPPS *p = vsh(job)->fps->pps;
    *offset = p->slice_start_offset[i];
    *count = p->num_ctus_in_slice[i];
    return true;
}

bool ff_vive_vsh_tile(uint64_t job, uint64_t col, uint64_t row, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h)
{
    const VVCPPS *p = vsh(job)->fps->pps;
    *x = p->col_bd[col];
    *y = p->row_bd[row];
    *w = p->r->col_width_val[col];
    *h = p->r->row_height_val[row];
    return true;
}

bool ff_vive_vsh_addresses(uint64_t job, uint64_t offset, uint64_t count)
{
    VVCSliceDerivation *s = vsh(job);
    s->sh->ctb_addr_in_curr_slice = s->fps->pps->ctb_addr_in_slice + offset;
    s->sh->num_ctus_in_curr_slice = count;
    return true;
}

bool ff_vive_vsh_alf_flags(uint64_t job, uint64_t *active, uint64_t *luma, uint64_t *cb, uint64_t *cr, uint64_t *cross, uint64_t *cc_cb, uint64_t *cc_cr)
{
    const H266RawSliceHeader *r = vsh(job)->sh->r;
    VVCSliceDerivation *s = vsh(job);
    *active = r->sh_alf_enabled_flag;
    *luma = r->sh_num_alf_aps_ids_luma;
    *cb = r->sh_alf_cb_enabled_flag;
    *cr = r->sh_alf_cr_enabled_flag;
    *cross = s->fps->sps->r->sps_ccalf_enabled_flag;
    *cc_cb = r->sh_alf_cc_cb_enabled_flag;
    *cc_cr = r->sh_alf_cc_cr_enabled_flag;
    return true;
}

bool ff_vive_vsh_luma_id(uint64_t job, uint64_t i, uint64_t *id)
{
    const H266RawSliceHeader *r = vsh(job)->sh->r;
    *id = r->sh_alf_aps_id_luma[i];
    return true;
}

bool ff_vive_vsh_chroma_id(uint64_t job, uint64_t kind, uint64_t *id)
{
    const H266RawSliceHeader *r = vsh(job)->sh->r;
    const uint8_t ids[] = { r->sh_alf_aps_id_chroma, r->sh_alf_cc_cb_aps_id, r->sh_alf_cc_cr_aps_id };
    *id = ids[kind];
    return true;
}

bool ff_vive_vsh_alf_available(uint64_t job, uint64_t id, uint64_t *yes)
{
    *yes = vsh(job)->fps->alf_list[id] != NULL;
    return true;
}

bool ff_vive_vsh_coding(uint64_t job, uint64_t *type, uint64_t *wp, uint64_t *pw, uint64_t *bw, uint64_t *init, uint64_t *from_ph, uint64_t *ph_delta, uint64_t *sh_delta, uint64_t *disabled, uint64_t *min_cb)
{
    const H266RawSliceHeader *r = vsh(job)->sh->r;
    const VVCPPS *p = vsh(job)->fps->pps;
    const H266RawPictureHeader *ph = vsh(job)->fps->ph.r;
    VVCSliceDerivation *s = vsh(job);
    *type = r->sh_slice_type;
    *wp = p->r->pps_wp_info_in_ph_flag;
    *pw = p->r->pps_weighted_pred_flag;
    *bw = p->r->pps_weighted_bipred_flag;
    *init = p->r->pps_init_qp_minus26;
    *from_ph = p->r->pps_qp_delta_info_in_ph_flag;
    *ph_delta = ph->ph_qp_delta;
    *sh_delta = r->sh_qp_delta;
    *disabled = r->sh_deblocking_filter_disabled_flag;
    *min_cb = s->fps->sps->r->sps_log2_min_luma_coding_block_size_minus2;
    return true;
}

bool ff_vive_vsh_weights(uint64_t job)
{
    VVCSH *sh = vsh(job)->sh;
    pred_weight_table(&sh->pwt, &sh->r->sh_pred_weight_table);
    return true;
}

bool ff_vive_vsh_qp(uint64_t job, uint64_t value)
{
    VVCSH *sh = vsh(job)->sh;
    sh->slice_qp_y = value;
    return true;
}

bool ff_vive_vsh_offsets(uint64_t job, uint64_t c, uint64_t *beta, uint64_t *tc)
{
    const H266RawSliceHeader *r = vsh(job)->sh->r;
    const int b[] = { r->sh_luma_beta_offset_div2, r->sh_cb_beta_offset_div2, r->sh_cr_beta_offset_div2 };
    const int t[] = { r->sh_luma_tc_offset_div2, r->sh_cb_tc_offset_div2, r->sh_cr_tc_offset_div2 };
    *beta = b[c]; *tc = t[c];
    return true;
}

bool ff_vive_vsh_publish_offsets(uint64_t job, uint64_t c, uint64_t beta, uint64_t tc)
{
    VVCSH *sh = vsh(job)->sh;
    sh->deblock.beta_offset[c] = beta; sh->deblock.tc_offset[c] = tc;
    return true;
}

#define VSH_PARTITION(suffix) { ph->ph_log2_diff_min_qt_min_cb_##suffix, ph->ph_log2_diff_max_bt_min_qt_##suffix, \
                                ph->ph_log2_diff_max_tt_min_qt_##suffix, ph->ph_max_mtt_hierarchy_depth_##suffix }

bool ff_vive_vsh_partitions(uint64_t job, uint64_t which, uint64_t *qt, uint64_t *bt, uint64_t *tt, uint64_t *mtt)
{
    const H266RawPictureHeader *ph = vsh(job)->fps->ph.r;
    const uint8_t fields[][4] = { VSH_PARTITION(intra_slice_luma), VSH_PARTITION(intra_slice_chroma), VSH_PARTITION(inter_slice) };
    *qt = fields[which][0]; *bt = fields[which][1]; *tt = fields[which][2]; *mtt = fields[which][3];
    return true;
}

#undef VSH_PARTITION

bool ff_vive_vsh_publish_partition(uint64_t job, uint64_t c, uint64_t qt, uint64_t bt, uint64_t tt, uint64_t mtt)
{
    VVCSH *sh = vsh(job)->sh;
    sh->min_qt_size[c] = qt; sh->max_bt_size[c] = bt;
    sh->max_tt_size[c] = tt; sh->max_mtt_depth[c] = mtt;
    return true;
}

bool ff_vive_vsh_subdivisions(uint64_t job, uint64_t intra, uint64_t *qp, uint64_t *offset)
{
    const H266RawPictureHeader *ph = vsh(job)->fps->ph.r;
    const uint8_t q[] = { ph->ph_cu_qp_delta_subdiv_inter_slice, ph->ph_cu_qp_delta_subdiv_intra_slice };
    const uint8_t o[] = { ph->ph_cu_chroma_qp_offset_subdiv_inter_slice, ph->ph_cu_chroma_qp_offset_subdiv_intra_slice };
    *qp = q[intra]; *offset = o[intra];
    return true;
}

bool ff_vive_vsh_publish_subdivisions(uint64_t job, uint64_t qp, uint64_t offset)
{
    VVCSH *sh = vsh(job)->sh;
    sh->cu_qp_delta_subdiv = qp; sh->cu_chroma_qp_offset_subdiv = offset;
    return true;
}

bool ff_vive_vsh_entry_flag(uint64_t job, uint64_t *active)
{
    VVCSliceDerivation *s = vsh(job);
    *active = s->fps->sps->r->sps_entry_point_offsets_present_flag;
    return true;
}

bool ff_vive_vsh_entries(uint64_t job)
{
    VVCSliceDerivation *s = vsh(job);
    const VVCPPS *p = s->fps->pps;
    const int n = s->sh->num_ctus_in_curr_slice;
    return vive_vvc_sh_entries((const uint8_t *)s->sh->ctb_addr_in_curr_slice, n * sizeof(uint32_t),
        (const uint8_t *)p->ctb_to_row_bd, p->ctb_height * sizeof(uint16_t),
        (const uint8_t *)p->ctb_to_col_bd, p->ctb_width * sizeof(uint16_t),
        (uint8_t *)s->sh->entry_point_start_ctu, sizeof(s->sh->entry_point_start_ctu),
        n, p->ctb_width, s->fps->sps->r->sps_entropy_coding_sync_enabled_flag, HAVE_BIGENDIAN);
}

int ff_vvc_decode_sh(VVCSH *sh, const VVCFrameParamSets *fps, const CodedBitstreamUnit *unit)
{
    VVCSliceDerivation context = {sh, fps, unit};
    uint64_t status;
    if (!vive_vvc_sh_derive((uintptr_t)&context, fps->sps != NULL, fps->pps != NULL,
                            (uint32_t)AVERROR_INVALIDDATA, &status))
        return AVERROR_INVALIDDATA;
    return (int32_t)status;
}
