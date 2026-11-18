/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavdevice/timefilter.h"

struct Scenario { double base, period, bandwidth, epoch; };

static void sample(double value)
{
    if (fwrite(&value, sizeof(value), 1, stdout) != 1) exit(1);
}

int main(void)
{
    const struct Scenario cases[] = {
        {1.0/44100,512,0.7,230.5}, {1.0/48000,128,3,0},
        {1,33366.666666667,1e-6,1700000000100000.0}, {1.0/90000,3003,0.01,-15.75}
    };
    for (unsigned c = 0; c < sizeof(cases)/sizeof(*cases); c++) {
        const struct Scenario p = cases[c];
        TimeFilter *clock = ff_timefilter_new(p.base, p.period, p.bandwidth);
        if (!clock) return 1;
        double wall = p.epoch;
        for (int i = 0; i < 768; i++) {
            double ticks = i % 29 ? p.period : p.period * 1.5;
            wall += ticks * p.base * 1.000013;
            double observed = wall + p.base * ((i*71 % 17) - 8);
            if (i == 131 || i == 512) ff_timefilter_reset(clock);
            sample(ff_timefilter_update(clock, observed, ticks));
            sample(ff_timefilter_eval(clock, p.period * 0.625));
            sample(ff_timefilter_eval(clock, -p.period * 1.1875));
        }
        ff_timefilter_destroy(clock);
    }
    return 0;
}
