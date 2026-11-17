/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_timefilter.h>
#include "libavutil/intfloat.h"

struct TimeFilter { uint8_t state[5 * sizeof(uint64_t)]; };

TimeFilter *ff_timefilter_new(double base, double period, double bandwidth)
{
    TimeFilter *s = av_malloc(sizeof(*s));
    if (s && !vive_timefilter_init(s->state, sizeof(s->state), av_double2int(base),
                                   av_double2int(period), av_double2int(bandwidth)))
        av_freep(&s);
    return s;
}

void ff_timefilter_destroy(TimeFilter *s) { av_free(s); }
void ff_timefilter_reset(TimeFilter *s) { vive_timefilter_reset(s->state, sizeof(s->state)); }

double ff_timefilter_update(TimeFilter *s, double now, double period)
{
    uint64_t bits;
    return vive_timefilter_update(s->state, sizeof(s->state), av_double2int(now), av_double2int(period), &bits)
        ? av_int2double(bits) : NAN;
}

double ff_timefilter_eval(TimeFilter *s, double delta)
{
    uint64_t bits;
    return vive_timefilter_eval(s->state, sizeof(s->state), av_double2int(delta), &bits)
        ? av_int2double(bits) : NAN;
}
