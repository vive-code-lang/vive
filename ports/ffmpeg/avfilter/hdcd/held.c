/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include "../held_audio_test.h"

int main(void)
{
    static const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    static const int32_t signal[] = {
        INT32_MIN, INT32_MAX, 0, -1, 0x59810000, -0x59810000,
        0x7ffff000, -0x2b1c3000, 0x15350000, -0x70000000, 0x00ff7f00
    };
    static const char *const options[] = {
        "bits_per_sample=20:force_pe=1",
        "bits_per_sample=24:force_pe=1:analyze_mode=pe",
        "bits_per_sample=16:analyze_mode=lle",
    };
    static const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_S32, AV_SAMPLE_FMT_S32P };
    av_log_set_level(AV_LOG_ERROR);
    for (int r = 0; r < 4; r++) {
        if (fesetround(modes[r]))
            return 1;
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 2; j++)
                if (held_audio_row("hdcd", options[i], formats[j], 44100,
                                   signal, sizeof(signal) / sizeof(signal[0]), 511))
                    return 1;
    }
    return 0;
}
