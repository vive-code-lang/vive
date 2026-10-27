/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in libavutil/rational.c in place of its five integer entry points. */
#include "vive_rational.h"

int av_reduce(int *dst_num, int *dst_den, int64_t num, int64_t den, int64_t max)
{
    uint64_t n, d, exact;
    av_assert0(vive_av_reduce(num, den, max, &n, &d, &exact));
    *dst_num = (int)n;
    *dst_den = (int)d;
    return exact;
}

static AVRational checked_rational(ViveBinaryRational *op, AVRational a, AVRational b)
{
    uint64_t n, d;
    av_assert0(op(a.num, a.den, b.num, b.den, &n, &d));
    return (AVRational){ (int)n, (int)d };
}

AVRational av_mul_q(AVRational a, AVRational b) { return checked_rational(vive_av_mul_q, a, b); }
AVRational av_div_q(AVRational a, AVRational b) { return checked_rational(vive_av_div_q, a, b); }
AVRational av_add_q(AVRational a, AVRational b) { return checked_rational(vive_av_add_q, a, b); }
AVRational av_sub_q(AVRational a, AVRational b) { return checked_rational(vive_av_sub_q, a, b); }
