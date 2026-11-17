/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include "../held_audio_test.h"

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    const double pattern[] = { .717, -.25, .031, -.175, 1.2, -1.75, .359, -0. };
    for (unsigned i = 0; i < sizeof(modes) / sizeof(*modes); ++i) {
        if (fesetround(modes[i]) ||
            held_audio_row("asubboost", "delay=1.125:dry=0.81:decay=0.67:cutoff=310:slope=.31",
                           AV_SAMPLE_FMT_DBLP, 8000, pattern, 8, 257))
            return 1;
    }
    return 0;
}
