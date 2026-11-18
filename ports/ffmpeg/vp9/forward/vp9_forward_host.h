/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_forward.h"
#include "vive_vpx_cursor.h"
#include "libavutil/avassert.h"

static void vp9_read_forward_probs(VP9Context *s, int previous)
{
#define FIELD(f) { offsetof(ProbContext, f), sizeof(((ProbContext *)0)->f) }
    static const uint32_t fields[][2] = {
        FIELD(tx8p), FIELD(tx16p), FIELD(tx32p), FIELD(skip), FIELD(mv_mode),
        FIELD(filter), FIELD(intra), FIELD(comp), FIELD(single_ref), FIELD(comp_ref),
        FIELD(y_mode), FIELD(partition), FIELD(mv_joint), FIELD(mv_comp),
    };
#undef FIELD
    VPXRangeCoder *c = &s->c;
    uint8_t cursor[32];
    uint64_t transform, reference;
    const size_t available = vive_vpx_load_cursor(cursor, c);
    av_assert0(vive_vp9_forward_header(c->buffer, available,
               (const uint8_t *)s->prob_ctx[previous].coef, sizeof(s->prob_ctx[previous].coef),
               (const uint8_t *)ff_vp9_model_pareto8, sizeof(ff_vp9_model_pareto8),
               (const uint8_t *)fields, sizeof(fields), cursor, sizeof(cursor),
               (uint8_t *)&s->prob.p, sizeof(s->prob.p), (uint8_t *)s->prob.coef, sizeof(s->prob.coef),
               HAVE_BIGENDIAN, s->s.h.lossless,
               s->s.h.keyframe || s->s.h.intraonly, s->s.h.filtermode == FILTER_SWITCHABLE,
               s->s.h.allowcompinter, s->s.h.highprecisionmvs, s->s.h.comppredmode,
               &transform, &reference));
    vive_vpx_store_cursor(c, cursor);
    s->s.h.txfmmode = transform;
    s->s.h.comppredmode = reference;
}
