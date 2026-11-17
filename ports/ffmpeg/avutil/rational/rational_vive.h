/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in libavutil/rational.c for the checked public entry points. */
#include "vive_rational.h"
#include <string.h>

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

AVRational av_d2q(double value, int max)
{
    uint64_t bits, n, d;
    memcpy(&bits, &value, sizeof(bits));
    av_assert0(vive_av_d2q(bits, max, &n, &d));
    return (AVRational){ (int)n, (int)d };
}

int av_nearer_q(AVRational q, AVRational q1, AVRational q2)
{
    uint64_t result;
    av_assert0(vive_av_nearer_q(q.num, q.den, q1.num, q1.den, q2.num, q2.den, &result));
    return (int)result;
}

int av_find_nearest_q_idx(AVRational q, const AVRational *list)
{
    uint64_t result;
    size_t count = 0;
    _Static_assert(sizeof(AVRational) == 8 && offsetof(AVRational, den) == 4, "AVRational layout");
    while (list[count].den)
        ++count;
    av_assert0(vive_av_find_nearest_q_idx(q.num, q.den, (const uint8_t *)list, count * sizeof(*list),
                                          HAVE_BIGENDIAN, &result));
    return (int)result;
}

uint32_t av_q2intfloat(AVRational q)
{
    uint64_t bits;
    av_assert0(vive_av_q2intfloat(q.num, q.den, &bits));
    return bits;
}

AVRational av_gcd_q(AVRational a, AVRational b, int max_den, AVRational def)
{
    uint64_t n, d;
    av_assert0(vive_av_gcd_q(a.num, a.den, b.num, b.den, max_den, def.num, def.den, &n, &d));
    return (AVRational){ (int)n, (int)d };
}
