/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_derived_ps.h"

typedef struct VVCWeightDerivation {
    PredWeightTable *dst;
    const H266RawPredWeightTable *raw;
} VVCWeightDerivation;

bool ff_vive_vph_weights_header(uint64_t job, uint64_t luma, uint64_t chroma, uint64_t n0, uint64_t n1)
{
    PredWeightTable *w = ((VVCWeightDerivation *)(uintptr_t)job)->dst;
    w->log2_denom[LUMA] = luma; w->log2_denom[CHROMA] = chroma;
    w->nb_weights[L0] = n0; w->nb_weights[L1] = n1;
    return true;
}

bool ff_vive_vph_weights_list(uint64_t job, uint64_t lx, uint64_t count, uint64_t luma, uint64_t chroma)
{
    const VVCWeightDerivation *v = (const VVCWeightDerivation *)(uintptr_t)job;
    const H266RawPredWeightTable *r = v->raw;
    PredWeightTable *w = v->dst;
    struct Inputs {
        const uint8_t *luma_flag, *chroma_flag;
        const int8_t *luma_weight, *luma_offset, *chroma_weight;
        const int16_t *chroma_offset;
    };
#define VPH_INPUTS(n) { r->luma_weight_l##n##_flag, r->chroma_weight_l##n##_flag, r->delta_luma_weight_l##n, \
                        r->luma_offset_l##n, &r->delta_chroma_weight_l##n[0][0], &r->delta_chroma_offset_l##n[0][0] }
    const struct Inputs inputs[] = { VPH_INPUTS(0), VPH_INPUTS(1) };
#undef VPH_INPUTS
    const struct Inputs *in = &inputs[lx];
    return vive_vvc_ps_weights(in->luma_flag, MAX_WEIGHTS, in->chroma_flag, MAX_WEIGHTS,
        (const uint8_t *)in->luma_weight, MAX_WEIGHTS, (const uint8_t *)in->luma_offset, MAX_WEIGHTS,
        (const uint8_t *)in->chroma_weight, 2 * MAX_WEIGHTS,
        (const uint8_t *)in->chroma_offset, 2 * MAX_WEIGHTS * sizeof(*in->chroma_offset),
        (uint8_t *)w->weight_flag[lx], sizeof(w->weight_flag[lx]), (uint8_t *)w->weight[lx], sizeof(w->weight[lx]),
        (uint8_t *)w->offset[lx], sizeof(w->offset[lx]), count, MAX_WEIGHTS, luma, chroma, HAVE_BIGENDIAN);
}

static void pred_weight_table(PredWeightTable *w, const H266RawPredWeightTable *r)
{
    VVCWeightDerivation context = {w, r};
    av_assert0(vive_vvc_ps_weight_table((uintptr_t)&context, r->luma_log2_weight_denom,
               r->delta_chroma_log2_weight_denom, r->num_weights_l0, r->num_weights_l1));
}
