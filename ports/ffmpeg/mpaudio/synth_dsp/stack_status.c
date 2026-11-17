/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Reproduce the uninitialized sumc[16] in FFmpeg's x86-64 planar SSE window. */
#include <stdint.h>
#include <stdio.h>
#include <xmmintrin.h>
#include "libavcodec/mpegaudiodsp.h"

__attribute__((noinline)) static void prime_stack(uint32_t word)
{
    volatile uint32_t slot[1024];
    for (int i = 0; i < 1024; i++)
        slot[i] = word;
}

int main(void)
{
    MPADSPContext dsp;
    _Alignas(32) float ring[1024], win[768], out[32];
    const uint32_t seeds[] = {0, 1, 0x7f800001, 0x3f800000, 1, 0};
    ff_mpadsp_init(&dsp);
    for (unsigned i = 0; i < 1024; i++)
        ring[i] = 1.0f;
    for (unsigned i = 0; i < 768; i++)
        win[i] = 1.0f;
    for (unsigned i = 0; i < sizeof(seeds) / sizeof(seeds[0]); i++) {
        int dither = 0;
        _mm_setcsr(_mm_getcsr() & ~0x3fu);
        prime_stack(seeds[i]);
        dsp.apply_window_float(ring, win, &dither, out, 1);
        unsigned status = _mm_getcsr() & 0x3f;
        printf("prior_word=%08x mxcsr_flags=%02x first=%a middle=%a\n",
               seeds[i], status, out[0], out[16]);
    }
}
