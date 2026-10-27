/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_JPEGLS_STATE_LOCAL
#include VIVE_JPEGLS_STATE_LOCAL
#else
#include "jpegls_state_vive.h"
#endif
#include "libavutil/avassert.h"

void ff_jpegls_init_state(JLSState *s)
{
    uint64_t twonear, range, qbpp, bpp, limit, seed;
    av_assert0(vive_jls_parameters(s->maxval, s->near, &twonear, &range, &qbpp, &bpp, &limit, &seed));
    s->twonear = twonear;
    s->range = range;
    s->qbpp = qbpp;
    s->bpp = bpp;
    s->limit = limit;
    av_assert0(vive_jls_contexts((uint8_t *)s->A, sizeof(s->A), (uint8_t *)s->B, sizeof(s->B),
                                 (uint8_t *)s->C, sizeof(s->C), (uint8_t *)s->N, sizeof(s->N),
                                 (uint8_t *)s->run_index, sizeof(s->run_index), HAVE_BIGENDIAN, seed));
}

void ff_jpegls_reset_coding_parameters(JLSState *s, int reset_all)
{
    uint64_t maxval, t1, t2, t3, period;
    av_assert0(vive_jls_reset(s->bpp, s->near, reset_all, s->maxval, s->T1, s->T2, s->T3,
                              s->reset, &maxval, &t1, &t2, &t3, &period));
    s->maxval = maxval;
    s->T1 = t1;
    s->T2 = t2;
    s->T3 = t3;
    s->reset = period;
    ff_dlog(NULL, "[JPEG-LS RESET] T=%i,%i,%i\n", s->T1, s->T2, s->T3);
}
