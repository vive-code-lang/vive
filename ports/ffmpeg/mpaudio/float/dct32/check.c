/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "dct32_adapter.h"

static uint32_t sample(uint32_t *seed, unsigned row)
{
    *seed = *seed * 1664525u + 1013904223u;
    if (row % 5 == 0)
        return *seed & 0x807fffffu;
    return (*seed & 0x807fffffu) | ((48 + (*seed >> 24) % 128) << 23);
}

static void fill(float *input, unsigned row, uint32_t *seed)
{
    uint32_t bits[32] = {0};
    if (row < 64) {
        bits[row % 32] = row < 32 ? 0x3f800000u : 0x80000000u;
    } else {
        for (unsigned i = 0; i < 32; i++) {
            uint32_t word = sample(seed, row);
            switch (row % 7) {
            case 0: bits[i] = word & 0x80000000u; break;
            case 1: bits[i] = i < 16 ? word : bits[31-i]; break;
            case 2: bits[i] = i < 16 ? word : bits[31-i] ^ 0x80000000u; break;
            case 3: bits[i] = (word & 3) ? 0 : word; break;
            default: bits[i] = word;
            }
        }
    }
    memcpy(input, bits, sizeof(bits));
}

static void compare(const MPADSPContext *dsp, unsigned rows)
{
    _Alignas(32) float input[32], expected[32], actual[32], scratch[32];
    uint32_t seed = 0x837aac95u;
    int profile = mp3_dct32_profile(dsp);
    assert(profile >= 0);
    for (unsigned row = 0; row < rows; row++) {
        fill(input, row, &seed);
        dsp->dct32_float(expected, input);
        assert(vive_mp3_dct32_block(dsp, input, actual, scratch));
        if (memcmp(expected, actual, sizeof(actual))) {
            for (unsigned i = 0; i < 32; i++)
                if (memcmp(expected+i, actual+i, sizeof(float)))
                    fprintf(stderr, "profile %d row %u sample %u stock=%a Surface=%a\n",
                            profile, row, i, expected[i], actual[i]);
            assert(0);
        }
    }
    memset(expected, 0xa5, sizeof(expected));
    memcpy(actual, expected, sizeof(expected));
    assert(!fesetround(FE_UPWARD));
    assert(!vive_mp3_dct32_block(dsp, input, actual, scratch));
    assert(!fesetround(FE_TONEAREST));
    assert(!memcmp(actual, expected, sizeof(expected)));
    printf("profile=%d rows=%u samples=%u upward_refusals=1\n", profile, rows, rows * 32);
}

int main(void)
{
    int cpu = av_get_cpu_flags();
    int flags[] = {0,
#if ARCH_X86
                   cpu & (AV_CPU_FLAG_MMX | AV_CPU_FLAG_MMXEXT | AV_CPU_FLAG_SSE | AV_CPU_FLAG_SSE2),
#endif
                   cpu};
    unsigned seen = 0;
    for (size_t i = 0; i < sizeof(flags) / sizeof(flags[0]); i++) {
        MPADSPContext dsp;
        av_force_cpu_flags(flags[i]);
        ff_mpadsp_init(&dsp);
        int profile = mp3_dct32_profile(&dsp);
        assert(profile >= 0);
        if (!(seen & (1u << profile))) {
            compare(&dsp, 4160);
            seen |= 1u << profile;
        }
    }
    av_force_cpu_flags(-1);
    return 0;
}
