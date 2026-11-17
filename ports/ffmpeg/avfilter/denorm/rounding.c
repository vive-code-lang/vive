/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include "../held_audio_test.h"

int main(void)
{
    static const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    static const char *types[] = { "dc", "ac", "square", "pulse" };
    static const uint32_t binary32[] = { 0, 0x80000000, 1, 0x34fffffd, 0x7f800011, 0xffc00019 };
    static const uint64_t binary64[] = {
        0, UINT64_C(0x8000000000000000), 1, UINT64_C(0x3e9aaaaaaaaaaaab),
        UINT64_C(0x7ff0000000000011), UINT64_C(0xfff8000000000019),
    };
    for (int m = 0; m < 4; m++) {
        if (fesetround(modes[m]))
            return 1;
        for (int t = 0; t < 4; t++) {
            char option[32];
            snprintf(option, sizeof(option), "level=-112.3:type=%s", types[t]);
            if (held_audio_row("adenorm", option, AV_SAMPLE_FMT_FLTP, 48000, binary32, 6, 521) ||
                held_audio_row("adenorm", option, AV_SAMPLE_FMT_DBLP, 48000, binary64, 6, 521))
                return 1;
        }
    }
    return 0;
}
