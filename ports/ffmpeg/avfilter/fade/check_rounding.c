/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include "../held_audio_test.h"

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    const char *curves[] = { "nofade", "tri", "qsin", "esin", "hsin", "log", "ipar", "qua",
                             "cub", "squ", "cbr", "par", "exp", "iqsin", "ihsin", "dese",
                             "desi", "losi", "sinc", "isinc", "quat", "quatr", "qsin2", "hsin2" };
    const uint32_t packed_float[] = { 0x3eb23456, 0xbf31f344, 0x3e888888, 0x00000001 };
    const double doubles[] = { .317, -.89, .031, 0x1p-999 };
    const int16_t shorts[] = { -10351, 23503, 7215, -2 };
    const int32_t words[] = { 163813489, -1700021004, 17, -2 };
    const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_S32, AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_DBL };
    const void *pattern[] = { shorts, words, packed_float, doubles };
    for (unsigned m = 0; m < sizeof(modes) / sizeof(*modes); ++m) {
        if (fesetround(modes[m]))
            return 1;
        for (unsigned c = 0; c < sizeof(curves) / sizeof(*curves); ++c) {
            char options[80];
            snprintf(options, sizeof(options), "t=in:ss=3:ns=127:c=%s:silence=0.12:unity=0.917", curves[c]);
            for (unsigned f = 0; f < sizeof(formats) / sizeof(*formats); ++f)
                if (held_audio_row("afade", options, formats[f], 48000, pattern[f], 4, 139))
                    return 1;
        }
    }
    return 0;
}
