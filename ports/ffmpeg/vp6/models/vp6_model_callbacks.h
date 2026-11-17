/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vp6_models_roots.h>
#include "libavutil/avassert.h"

bool ff_vp6_model_probability(uint64_t coder, uint64_t threshold, uint64_t *bit)
{
    *bit = vpx_rac_get_prob_branchy((VPXRangeCoder *)(uintptr_t)coder, threshold);
    return true;
}

bool ff_vp6_model_bits(uint64_t coder, uint64_t width, uint64_t *value)
{
    *value = vp56_rac_gets((VPXRangeCoder *)(uintptr_t)coder, width);
    return true;
}

bool ff_vp6_vector_bit(uint64_t coder, uint64_t threshold, uint64_t *bit)
{
    *bit = vpx_rac_get_prob((VPXRangeCoder *)(uintptr_t)coder, threshold);
    return true;
}

bool ff_vp6_vector_short(uint64_t context, uint64_t axis, uint64_t *value)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    *value = vp56_rac_get_tree(&s->c, ff_vp56_pva_tree, s->modelp->vector_pdv[axis]);
    return true;
}
