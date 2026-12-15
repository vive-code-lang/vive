/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>
#include <string.h>
#include "vive.h"

int main(void) {
    const uint8_t one[4] = {0, 0, 0x80, 0x3f};
    const uint8_t half[4] = {0, 0, 0, 0x3f};
    const uint64_t two = UINT64_C(0x4000000000000000);
    uint8_t square[4], result[4];
    if (!vive_wide_fma(one, 4, square, 4, two, two).ok) return 1;
    if (!vive_wide_root(square, 4, result, 4, 1).ok) return 2;
    return memcmp(result, half, 4) != 0;
}
