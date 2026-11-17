/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

void ff_mpadsp_apply_window_float(float *, float *, int *, float *, ptrdiff_t);

static uint32_t payload(float sample)
{
    uint32_t bits;
    memcpy(&bits, &sample, sizeof(bits));
    return bits;
}

int main(void)
{
#if defined(__x86_64__)
    _Alignas(32) float history[1024], window[768], output[64];
    int grouped = 1, linear = 1;
    for (size_t i = 0; i < 1024; i++) {
        uint32_t bits = 0x7fc10000u + i;
        memcpy(history + i, &bits, sizeof(bits));
    }
    for (size_t i = 0; i < 768; i++)
        window[i] = 1;
    for (int stride = 1; stride <= 2; stride++) {
        int dither = 0;
        ff_mpadsp_apply_window_float(history, window, &dither, output, stride);
        uint32_t first = payload(output[0]), tail = payload(output[13 * stride]);
        linear  &= first == 0x7fc101d0 && tail == 0x7fc101dd;
        grouped &= first == 0x7fc10010 && tail == (stride == 1 ? 0x7fc1019d : 0x7fc101dd);
    }
    printf("%d\n", grouped ? 1 : linear ? 0 : -1);
#else
    puts("0");
#endif
}
