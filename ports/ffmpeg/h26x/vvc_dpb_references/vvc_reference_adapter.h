/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_REFERENCE_ADAPTER_H
#define VIVE_VVC_REFERENCE_ADAPTER_H
#include <vive_vvc_dpb_references.h>

typedef struct VDRJob {
    VVCContext *s;
    VVCFrameContext *fc;
    SliceContext *sc;
    int error;
} VDRJob;

#define VDR_JOB(n) VDRJob *n = (VDRJob *)(uintptr_t)job
#define VDR_FRAME(h) ((VVCFrame *)(uintptr_t)(h))
#define VDR_LISTS(h) ((const H266RefPicLists *)(uintptr_t)(h))

bool ff_vdr_current(uint64_t job, uint64_t *frame)
{ VDR_JOB(j); *frame = (uintptr_t)j->fc->ref; return true; }
bool ff_vdr_dpb_count(uint64_t job, uint64_t *count)
{ VDR_JOB(j); *count = FF_ARRAY_ELEMS(j->fc->DPB); return true; }
bool ff_vdr_dpb_frame(uint64_t job, uint64_t index, uint64_t *frame)
{ VDR_JOB(j); *frame = (uintptr_t)&j->fc->DPB[index]; return true; }
bool ff_vdr_release(uint64_t job, uint64_t frame)
{ VDR_JOB(j); ff_vvc_unref_frame(j->fc, VDR_FRAME(frame), 0); return true; }
bool ff_vdr_mark(uint64_t frame, uint64_t kind)
{
    static const int flags[] = {0, VVC_FRAME_FLAG_SHORT_REF, VVC_FRAME_FLAG_LONG_REF};
    mark_ref(VDR_FRAME(frame), flags[kind]); return true;
}
bool ff_vdr_find(uint64_t job, uint64_t poc, uint64_t msb, uint64_t *frame)
{ VDR_JOB(j); *frame = (uintptr_t)find_ref_idx(j->s, j->fc, poc, msb); return true; }
bool ff_vdr_missing(uint64_t job, uint64_t poc, uint64_t *frame)
{
    VDR_JOB(j); *frame = (uintptr_t)generate_missing_ref(j->s, j->fc, poc);
    if (*frame) return true;
    j->error = AVERROR(ENOMEM);
    return false;
}
bool ff_vdr_recovery(uint64_t job, uint64_t *nal, uint64_t *suppress, uint64_t *pending,
                     uint64_t *allow_corrupt, uint64_t *show_all)
{
    VDR_JOB(j);
    *nal = j->s->vcl_unit_type; *suppress = j->s->no_output_before_recovery_flag;
    *pending = !GDR_IS_RECOVERED(j->s);
    *allow_corrupt = !!(j->s->avctx->flags & AV_CODEC_FLAG_OUTPUT_CORRUPT);
    *show_all = !!(j->s->avctx->flags2 & AV_CODEC_FLAG2_SHOW_ALL);
    return true;
}
bool ff_vdr_frame_poc(uint64_t frame, uint64_t *poc)
{ *poc = VDR_FRAME(frame)->poc; return true; }
bool ff_vdr_corrupt(uint64_t frame, uint64_t *corrupt)
{ *corrupt = !!(VDR_FRAME(frame)->flags & VVC_FRAME_FLAG_CORRUPT); return true; }
bool ff_vdr_set_corrupt(uint64_t frame)
{ VDR_FRAME(frame)->flags |= VVC_FRAME_FLAG_CORRUPT; return true; }
bool ff_vdr_shape(uint64_t frame, uint64_t *subpics, uint64_t *min_cb, uint64_t *ctb)
{
    const VVCSPS *s = VDR_FRAME(frame)->sps;
    *subpics = s->r->sps_num_subpics_minus1; *min_cb = s->min_cb_size_y; *ctb = s->ctb_log2_size_y;
    return true;
}
bool ff_vdr_axis(uint64_t frame, uint64_t side, uint64_t *extent, uint64_t *coded,
                 uint64_t *maximum, uint64_t *before, uint64_t *after)
{
    const VVCFrame *f = VDR_FRAME(frame);
    const H266RawPPS *p = f->pps->r;
    const H266RawSPS *s = f->sps->r;
    if (!side) {
        *extent = f->ref_width; *coded = p->pps_pic_width_in_luma_samples;
        *maximum = s->sps_pic_width_max_in_luma_samples;
        *before = f->scaling_win.left_offset; *after = f->scaling_win.right_offset;
    } else {
        *extent = f->ref_height; *coded = p->pps_pic_height_in_luma_samples;
        *maximum = s->sps_pic_height_max_in_luma_samples;
        *before = f->scaling_win.top_offset; *after = f->scaling_win.bottom_offset;
    }
    return true;
}
bool ff_vdr_candidate(uint64_t job, uint64_t lx, uint64_t index, uint64_t frame, uint64_t poc, uint64_t kind, uint64_t scaled)
{
    VDR_JOB(j); VVCRefPic *r = &j->sc->rpl[lx].refs[index];
    r->ref = VDR_FRAME(frame); r->poc = poc; r->is_lt = kind == 2 ? VVC_FRAME_FLAG_LONG_REF : 0;
    r->is_scaled = scaled; return true;
}
bool ff_vdr_scale(uint64_t job, uint64_t lx, uint64_t i, uint64_t x, uint64_t y)
{ VDR_JOB(j); VVCRefPic *r = &j->sc->rpl[lx].refs[i]; r->scale[0] = x; r->scale[1] = y; return true; }
bool ff_vdr_count(uint64_t job, uint64_t lx, uint64_t *count, uint64_t *capacity)
{ VDR_JOB(j); *count = j->sc->rpl[lx].nb_refs; *capacity = VVC_MAX_REF_ENTRIES; return true; }
bool ff_vdr_set_count(uint64_t job, uint64_t lx, uint64_t count)
{ VDR_JOB(j); j->sc->rpl[lx].nb_refs = count; return true; }
bool ff_vdr_slice_range(uint64_t job, uint64_t *i, uint64_t *cap, uint64_t *ctus)
{ VDR_JOB(j); *i = j->sc->slice_idx; *cap = j->fc->ref->nb_rpl_elems; *ctus = j->sc->sh.num_ctus_in_curr_slice; return true; }
bool ff_vdr_bind_ctu(uint64_t job, uint64_t i, uint64_t slice)
{ VDR_JOB(j); VVCFrame *r = j->fc->ref; r->rpl_tab[j->sc->sh.ctb_addr_in_curr_slice[i]] = &r->rpl[slice]; return true; }
bool ff_vdr_bind_slice(uint64_t job)
{ VDR_JOB(j); j->sc->rpl = j->fc->ref->rpl_tab[j->sc->sh.ctb_addr_in_curr_slice[0]]->refPicList; return true; }

bool ff_vdr_headers(uint64_t job, uint64_t *in_ph, uint64_t *ph, uint64_t *sh, uint64_t *poc, uint64_t *modulus,
                    uint64_t *weighted, uint64_t *tmvp, uint64_t *l0, uint64_t *index, uint64_t *ctb)
{
    VDR_JOB(j); const VVCSPS *s = j->fc->ps.sps;
    const VVCPH *p = &j->fc->ps.ph;
    const H266RawSliceHeader *r = j->sc->sh.r;
    *in_ph = j->fc->ps.pps->r->pps_rpl_info_in_ph_flag;
    *ph = (uintptr_t)&p->r->ph_ref_pic_lists; *sh = (uintptr_t)&r->sh_ref_pic_lists;
    *poc = p->poc; *modulus = s->max_pic_order_cnt_lsb;
    *weighted = s->r->sps_weighted_pred_flag | s->r->sps_weighted_bipred_flag;
    *tmvp = p->r->ph_temporal_mvp_enabled_flag; *l0 = r->sh_collocated_from_l0_flag;
    *index = r->sh_collocated_ref_idx; *ctb = s->ctb_log2_size_y;
    return true;
}
bool ff_vdr_syntax(uint64_t lists, uint64_t lx, uint64_t *n, uint64_t *in_header)
{ const H266RefPicListStruct *r = &VDR_LISTS(lists)->rpl_ref_list[lx]; *n = r->num_ref_entries; *in_header = r->ltrp_in_header_flag; return true; }
bool ff_vdr_entry(uint64_t lists, uint64_t lx, uint64_t i, uint64_t *inter, uint64_t *st, uint64_t *mag, uint64_t *negative)
{
    const H266RefPicListStruct *r = &VDR_LISTS(lists)->rpl_ref_list[lx];
    *inter = r->inter_layer_ref_pic_flag[i]; *st = r->st_ref_pic_flag[i];
    *mag = r->abs_delta_poc_st[i]; *negative = r->strp_entry_sign_flag[i]; return true;
}
bool ff_vdr_long(uint64_t lists, uint64_t lx, uint64_t j, uint64_t *inl, uint64_t *hdr, uint64_t *present, uint64_t *cycle)
{
    const H266RefPicLists *r = VDR_LISTS(lists); *inl = r->rpl_ref_list[lx].rpls_poc_lsb_lt[j];
    *hdr = r->poc_lsb_lt[lx][j]; *present = r->delta_poc_msb_cycle_present_flag[lx][j];
    *cycle = r->delta_poc_msb_cycle_lt[lx][j]; return true;
}
bool ff_vdr_unsupported(uint64_t job)
{ VDR_JOB(j); avpriv_report_missing_feature(j->fc->log_ctx, "Inter layer ref"); j->error = AVERROR_PATCHWELCOME; return true; }
bool ff_vdr_col_candidate(uint64_t job, uint64_t lx, uint64_t i, uint64_t *frame, uint64_t *scaled)
{ VDR_JOB(j); const VVCRefPic *r = &j->sc->rpl[lx].refs[i]; *frame = (uintptr_t)r->ref; *scaled = r->is_scaled; return true; }
bool ff_vdr_set_col(uint64_t job, uint64_t frame)
{ VDR_JOB(j); j->fc->ref->collocated_ref = VDR_FRAME(frame); return true; }
#undef VDR_LISTS
#undef VDR_FRAME
#undef VDR_JOB
#endif
