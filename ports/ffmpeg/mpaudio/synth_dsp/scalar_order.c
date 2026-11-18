/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Compile beside the pinned scalar DCT with its native optimization flags. */
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
void ff_dct32_float(float *, const float *);

static int flags(float scale)
{
    float input[32], out[32];
    for (int i = 0; i < 32; i++)
        input[i] = ((i * 137 + 53) % 257 - 128) * scale;
    feclearexcept(FE_ALL_EXCEPT);
    ff_dct32_float(out, input);
    return fetestexcept(FE_ALL_EXCEPT);
}

int main(void)
{
    float impulse[32] = {INFINITY}, out[32];
    feclearexcept(FE_ALL_EXCEPT);
    ff_dct32_float(out, impulse);
    int invalid = !!fetestexcept(FE_INVALID);
    int overflow = !!(flags(0x1p80f) & FE_OVERFLOW);
    int underflow = !!(flags(0x1p-90f) & FE_UNDERFLOW);
    /* The extra zero multiplies see infinity. Two discarded products overflow
       or underflow on scales at which the DCT outputs remain normal. */
    static const unsigned sample[] = {0, 6, 27, 30};
    static const unsigned scalar[] = {0, 0, 2, 5}, packed[] = {7, 30, 10, 26};
    static const unsigned repeated[] = {0, 1, 14, 5};
    int plain = !invalid && !overflow && !underflow;
    int reused = plain;
    int slp = invalid && overflow && underflow;
    for (int i = 0; i < 32; i++) {
        uint32_t bits = 0x7fc10000u + i;
        memcpy(&impulse[i], &bits, sizeof(bits));
    }
    ff_dct32_float(out, impulse);
    for (unsigned i = 0; i < sizeof(sample) / sizeof(sample[0]); i++) {
        uint32_t bits;
        memcpy(&bits, &out[sample[i]], sizeof(bits));
        plain &= bits == 0x7fc10000u + scalar[i];
        slp &= bits == 0x7fc10000u + packed[i];
        reused &= bits == 0x7fc10000u + repeated[i];
    }
    printf("%d\n", slp ? 3 : plain ? 0 : reused ? 4 : -1);
}
