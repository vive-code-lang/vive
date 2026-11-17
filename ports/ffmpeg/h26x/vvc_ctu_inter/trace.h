/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>

static void vci_trace_field(FILE *out, const MvField *f)
{
    fprintf(out, " %d,%d,%d,%d", f->pred_flag, f->hpel_if_idx, f->bcw_idx, f->ciip_flag);
    for (int l = 0; l < 2; l++) {
        if (f->pred_flag & (1 << l))
            fprintf(out, ",%d,%d,%d", f->ref_idx[l], f->mv[l].x, f->mv[l].y);
    }
}

static int inter_data(VVCLocalContext *lc)
{
    static FILE *trace;
    const CABACContext *cc = &lc->ep->cc;
    const ptrdiff_t before = cc->bytestream - cc->bytestream_start;
    int low = cc->low, range = cc->range;
    const int rc = vci_unobserved(lc);
    const CodingUnit *cu = lc->cu;
    const PredictionUnit *pu = &cu->pu;
    const MotionInfo *mi = &pu->mi;
    if (!trace) {
        trace = fopen(getenv("VVC_INTER_TRACE"), "wb");
        av_assert0(trace);
    }
    fprintf(trace, "%d %d %d %d %d %d %d %d %td %d %d %td %d %d",
            lc->fc->ps.ph.poc, cu->x0, cu->y0, cu->cb_width, cu->cb_height, cu->pred_mode,
            cu->skip_flag, rc, before, low, range, cc->bytestream - cc->bytestream_start, cc->low, cc->range);
    fprintf(trace, " %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d",
            pu->general_merge_flag, pu->merge_subblock_flag, pu->merge_gpm_flag, cu->ciip_flag,
            pu->mmvd_merge_flag, pu->sym_mvd_flag, pu->inter_affine_flag, pu->bdof_flag, pu->dmvr_flag,
            mi->pred_flag, mi->motion_model_idc, mi->hpel_if_idx, mi->bcw_idx,
            mi->num_sb_x, mi->num_sb_y, pu->gpm_partition_idx);
    for (int l = 0; l < 2; l++) {
        if (mi->pred_flag & (1 << l)) {
            fprintf(trace, " %d", mi->ref_idx[l]);
            for (int cp = 0; cp <= mi->motion_model_idc; cp++)
                fprintf(trace, ",%d,%d", mi->mv[l][cp].x, mi->mv[l][cp].y);
        }
    }
    if (pu->merge_gpm_flag) {
        vci_trace_field(trace, &pu->gpm_mv[0]);
        vci_trace_field(trace, &pu->gpm_mv[1]);
    }
    fprintf(trace, " H%d", lc->ep->num_hmvp);
    for (int i = 0; i < lc->ep->num_hmvp; i++) vci_trace_field(trace, &lc->ep->hmvp[i]);
    fprintf(trace, " I%d", lc->ep->num_hmvp_ibc);
    for (int i = 0; i < lc->ep->num_hmvp_ibc; i++) vci_trace_field(trace, &lc->ep->hmvp_ibc[i]);
    fputc('\n', trace);
    return rc;
}
