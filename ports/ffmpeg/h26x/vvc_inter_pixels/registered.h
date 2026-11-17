/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vvc_inter_pixels/blend.h>
#include <vvc_inter_pixels/flow.h>
#include <vvc_inter_pixels/dmvr.h>

static void FUNC(vvci_install)(VVCInterDSPContext *inter)
{
    inter->avg = FUNC(avg);
    inter->w_avg = FUNC(w_avg);
    inter->put_ciip = FUNC(put_ciip);
    inter->put_gpm = FUNC(put_gpm);
    inter->fetch_samples = FUNC(fetch_samples);
    inter->bdof_fetch_samples = FUNC(bdof_fetch_samples);
    inter->apply_prof = FUNC(apply_prof);
    inter->apply_prof_uni = FUNC(apply_prof_uni);
    inter->apply_prof_uni_w = FUNC(apply_prof_uni_w);
    inter->apply_bdof = FUNC(apply_bdof);
    inter->dmvr[0][0] = FUNC(dmvr);
    inter->dmvr[0][1] = FUNC(dmvr_h);
    inter->dmvr[1][0] = FUNC(dmvr_v);
    inter->dmvr[1][1] = FUNC(dmvr_hv);
    inter->sad = vvc_sad;
}
