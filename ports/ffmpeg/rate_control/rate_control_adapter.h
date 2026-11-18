/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_rate_control.h"
#include "stats_adapter.h"
#include "quantizer_adapter.h"
#include "plans_adapter.h"

static void adaptive_quantization(RateControlContext *rcc, MPVMainEncContext *m, double q)
{
    MPVEncContext *s = &m->s;
    const AVCodecContext *a = s->c.avctx;
    const float masks[] = { a->lumi_masking, a->dark_masking, a->temporal_cplx_masking,
                            a->spatial_cplx_masking, a->p_masking, m->border_masking };
    size_t n = s->c.mb_num;
    size_t size = s->c.mb_height * s->c.mb_stride;
#define INPUT(f, len) (const uint8_t *)(f), (len)*sizeof(*(f))
#define OUTPUT(f, len) (uint8_t *)(f), (len)*sizeof(*(f))
    av_assert0(vive_rc_adaptive(INPUT(s->c.mb_index2xy,n), INPUT(s->mb_var,size), INPUT(s->mc_mb_var,size),
                                INPUT(s->mb_mean,size), INPUT(s->mb_type,size), (const uint8_t *)masks, sizeof(masks),
                                OUTPUT(rcc->cplx_tab,n), OUTPUT(rcc->bits_tab,n), OUTPUT(s->lambda_table,size),
                                n, s->c.mb_width, s->c.mb_height, s->c.mb_stride, av_double2int(q),
                                a->mb_lmin, a->mb_lmax, !!(s->mpv_flags & FF_MPV_FLAG_NAQ), HAVE_BIGENDIAN));
#undef OUTPUT
#undef INPUT
}

#include "estimate_adapter.h"
