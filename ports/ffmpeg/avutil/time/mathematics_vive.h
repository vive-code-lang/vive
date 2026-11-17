/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Public timestamp ABI. Rational fields and signed values travel in word registers. */
#include "time_api.h"

#define TIME_RESULT(root, ...) do {                               \
        uint64_t result;                                         \
        av_assert0(vive_##root(__VA_ARGS__, &result));            \
        return (int64_t)result;                                  \
    } while (0)

int64_t av_gcd(int64_t a, int64_t b)
{
    TIME_RESULT(av_gcd, a, b);
}

int64_t av_rescale_rnd(int64_t a, int64_t b, int64_t c, enum AVRounding rnd)
{
    TIME_RESULT(av_rescale_rnd, a, b, c, rnd);
}

int64_t av_rescale(int64_t a, int64_t b, int64_t c)
{
    return av_rescale_rnd(a, b, c, AV_ROUND_NEAR_INF);
}

int64_t av_rescale_q_rnd(int64_t a, AVRational b, AVRational c, enum AVRounding rnd)
{
    TIME_RESULT(av_rescale_q_rnd, a, b.num, b.den, c.num, c.den, rnd);
}

int64_t av_rescale_q(int64_t a, AVRational b, AVRational c)
{
    return av_rescale_q_rnd(a, b, c, AV_ROUND_NEAR_INF);
}

int av_compare_ts(int64_t a, AVRational ta, int64_t b, AVRational tb)
{
    TIME_RESULT(av_compare_ts, a, ta.num, ta.den, b, tb.num, tb.den);
}

int64_t av_compare_mod(uint64_t a, uint64_t b, uint64_t mod)
{
    TIME_RESULT(av_compare_mod, a, b, mod);
}

int64_t av_add_stable(AVRational clock, int64_t ts, AVRational step, int64_t inc)
{
    TIME_RESULT(av_timestamp_add, clock.num, clock.den, ts, step.num, step.den, inc);
}

int64_t av_rescale_delta(AVRational in, int64_t ts, AVRational samples, int duration,
                         int64_t *last, AVRational out)
{
    uint64_t result, next;
    av_assert0(vive_av_rescale_timestamp_delta(in.num, in.den, ts, samples.num, samples.den,
                                               duration, *last, out.num, out.den, &result, &next));
    *last = (int64_t)next;
    return (int64_t)result;
}

#undef TIME_RESULT
