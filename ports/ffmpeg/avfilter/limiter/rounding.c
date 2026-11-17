/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include "../held_audio_test.h"

int main(void)
{
    static const int round[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    static const uint64_t samples[] = {
        UINT64_C(0x3ff200000000000a), UINT64_C(0xbfe92c5f49e23003), 1,
        UINT64_C(0x8000000000000000), UINT64_C(0x4003000000000001), UINT64_C(0x3fd230e000000002),
    };
    for (int i = 0; i < 4; i++)
        if (fesetround(round[i]) ||
            held_audio_row("alimiter", "limit=.25:attack=.6:release=17:asc=1",
                           AV_SAMPLE_FMT_DBL, 44100, samples, 6, 521))
            return 1;
    return 0;
}
