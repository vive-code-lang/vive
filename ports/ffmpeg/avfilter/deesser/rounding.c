/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2018 Chris Johnson. See LICENSE. */
#include <fenv.h>
#include "../held_audio_test.h"

int main(void)
{
    static const int round[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    static const char *modes[] = { "i", "o", "e" };
    static const uint64_t samples[] = {
        0, UINT64_C(0x8000000000000000), 1, UINT64_C(0x3e9aaaaaaaaaaaab),
        UINT64_C(0x3feaaaaaaaaaaaae), UINT64_C(0xbfee1233456789ab),
    };
    for (int r = 0; r < 4; r++) {
        if (fesetround(round[r]))
            return 1;
        for (int i = 0; i < 3; i++) {
            char options[48];
            snprintf(options, sizeof(options), "i=.73:m=.23:f=.47:s=%s", modes[i]);
            if (held_audio_row("deesser", options, AV_SAMPLE_FMT_DBLP, 48000, samples, 6, 521))
                return 1;
        }
    }
    return 0;
}
