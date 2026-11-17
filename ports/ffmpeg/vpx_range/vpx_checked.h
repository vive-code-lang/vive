/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "value-results/vive_vpx_begin.h"
#include "value-results/vive_vpx_end.h"
#include "value-results/vive_vpx_normalize.h"
#include "value-results/vive_vpx_symbol.h"

static av_always_inline unsigned vpx_rac_renorm(VPXRangeCoder *c)
{
    struct vive_vpx_normalize_result n =
        vive_vpx_normalize(c->buffer, c->buffer < c->end ? 2 : 0, c->high, c->bits, c->code_word);
    c->buffer += n.out_consumed;
    c->high = n.out_range;
    c->bits = n.out_count;
    return n.out_word;
}

static av_always_inline int vpx_rac_get_prob(VPXRangeCoder *c, uint8_t prob)
{
    struct vive_vpx_symbol_result s =
        vive_vpx_symbol(c->buffer, c->buffer < c->end ? 2 : 0, c->high, c->bits, c->code_word, prob);
    c->buffer += s.out_consumed;
    c->high = s.out_range;
    c->bits = s.out_count;
    c->code_word = s.out_word;
    return s.out_bit;
}

static av_always_inline int vpx_rac_get_prob_branchy(VPXRangeCoder *c, int prob)
{
    return vpx_rac_get_prob(c, prob);
}

static av_always_inline int vpx_rac_get(VPXRangeCoder *c)
{
    return vpx_rac_get_prob(c, 128);
}

static av_always_inline int vpx_rac_is_end(VPXRangeCoder *c)
{
    struct vive_vpx_end_result end = vive_vpx_end(c->buffer >= c->end, c->bits, c->end_reached);
    c->end_reached = end.out_count;
    return end.out_reached;
}
