/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/mpegaudiodsp.h"
#include "libavutil/intreadwrite.h"
#include "windows.h"

#if ARCH_X86
const float *read_native_packed(void);
#endif

static void equal(const char *name, const uint8_t *actual, const void *reference,
                  size_t words, unsigned big)
{
    for (size_t i = 0; i < words; ++i) {
        uint32_t ref;
        memcpy(&ref, (const uint8_t *)reference + 4*i, 4);
        uint32_t got = big ? AV_RB32(actual+4*i) : AV_RL32(actual+4*i);
        if (got != ref) {
            fprintf(stderr, "%s[%zu] got %08" PRIx32 " expected %08" PRIx32 "\n", name, i, got, ref);
            abort();
        }
    }
}

int main(int argc, char **argv)
{
    static const int modes[] = { FE_TONEAREST, FE_TOWARDZERO, FE_UPWARD, FE_DOWNWARD };
    uint8_t fixed[1280], floating[1280], synthesis[3072], packed[5120];
    MPADSPContext dsp;
    assert(argc == 2);
    int mode = modes[atoi(argv[1])];
    assert(fesetround(mode) == 0);
    feclearexcept(FE_ALL_EXCEPT);
    ff_mpadsp_init(&dsp);
    int mdct_flags = fetestexcept(FE_ALL_EXCEPT);
    ff_mpa_synth_init_fixed();
    ff_mpa_synth_init_float();
    for (int big = 0; big <= 1; ++big) {
        memset(fixed, 0, sizeof(fixed));
        memset(floating, 0, sizeof(floating));
        feclearexcept(FE_ALL_EXCEPT);
        assert(vive_mpa_windows_mdct(fixed, sizeof(fixed), floating, sizeof(floating), big));
        int flags = fetestexcept(FE_ALL_EXCEPT);
        assert(fegetround() == mode);
        if (flags != mdct_flags) {
            fprintf(stderr, "MDCT FP flags: checked %d stock %d\n", flags, mdct_flags);
            abort();
        }
        equal("fixed MDCT", fixed, ff_mdct_win_fixed, 320, big);
        equal("float MDCT", floating, ff_mdct_win_float, 320, big);
        assert(vive_mpa_windows_packed(floating, sizeof(floating), packed, sizeof(packed)));
#if ARCH_X86
        equal("four-lane MDCT", packed, read_native_packed(), 1280, big);
#endif
        for (unsigned is_float = 0; is_float != 2; ++is_float) {
            memset(synthesis, 0xa5, sizeof(synthesis));
            assert(vive_mpa_windows_synthesis(synthesis, sizeof(synthesis), big, is_float));
            equal(is_float ? "float synthesis" : "fixed synthesis", synthesis,
                  is_float ? (const void *)ff_mpa_synth_window_float : (const void *)ff_mpa_synth_window_fixed,
                  768, big);
        }
    }
    printf("round=%s MDCT=2x320 synthesis=2x768 packed_x86=%d endian=both flags=%d\n",
           argv[1], ARCH_X86, mdct_flags);
}
