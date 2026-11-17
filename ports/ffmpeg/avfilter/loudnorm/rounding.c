/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include "../held_audio_test.h"

int main(void)
{
    static const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    static const uint64_t values[] = {
        0, UINT64_C(0x8000000000000000), 1, UINT64_C(0x3e9aaaaaaaaaaaab),
        UINT64_C(0x3feaaaaaaaaaaaae), UINT64_C(0xbfee1233456789ab),
        UINT64_C(0x7ff0000000000011), UINT64_C(0xfff800000000002d), UINT64_C(0xfff0000000000000),
    };
    const char *settings = "I=-18:LRA=9:TP=-1:measured_I=-24:measured_LRA=5:measured_TP=-10:measured_thresh=-40";
    for (int i = 0; i < 4; i++)
        if (fesetround(modes[i]) || held_audio_row("loudnorm", settings, AV_SAMPLE_FMT_DBL, 48000, values, sizeof(values) / sizeof(*values), 521))
            return 1;
    return 0;
}
