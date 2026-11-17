/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdalign.h>
#include <stdint.h>
#include <stdio.h>
#include "libavcodec/lossless_audiodsp.h"

static uint32_t sample(uint32_t *s) { return *s = *s * 1664525u + 1013904223u; }

int main(void)
{
    LLAudDSPContext dsp;
    ff_llauddsp_init(&dsp);
    uint32_t seed = 0x5a115a11;
    static const int sizes[] = {16,32,48,64,128,256,384,512,768,1280};
    static const int directions[] = {-5,-1,0,1,7};
    alignas(64) int16_t coeff[1280], history16[1280+32], change[1280+32];
    alignas(64) int32_t history32[1280+32];
    for (unsigned t=0; t<sizeof(sizes)/sizeof(sizes[0]); t++) {
        int n = sizes[t];
        for (int wide=0; wide<2; wide++) for (int alias=0; alias<2; alias++)
        for (unsigned m=0; m<sizeof(directions)/sizeof(directions[0]); m++)
        for (int shift=0; shift<8; shift++) {
            for (int i=0; i<n; i++) coeff[i] = (int16_t)sample(&seed);
            for (int i=0; i<n+32; i++) {
                history16[i] = (int16_t)sample(&seed);
                history32[i] = (int32_t)sample(&seed);
                change[i] = (int16_t)sample(&seed);
            }
            const int16_t *adjust = alias ? history16 + shift : change + shift;
            const int16_t *sig = history16 + (7-shift);
            if (wide && alias) {
                /* Both read-only operands can borrow the same object. */
                sig = NULL;
                adjust = (const int16_t *)((const uint8_t *)history32 + shift*sizeof(int16_t));
            }
            int32_t sum = wide ? dsp.scalarproduct_and_madd_int32(coeff,history32+(7-shift),adjust,n,directions[m])
                               : dsp.scalarproduct_and_madd_int16(coeff,sig,adjust,n,directions[m]);
            fwrite(&sum,sizeof(sum),1,stdout); fwrite(coeff,sizeof(*coeff),n,stdout);
        }
    }
    return ferror(stdout);
}
