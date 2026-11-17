/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <string.h>
#include "tables_api.h"
#include "../windows/windows.h"

static uint8_t small[512 * 16 * 4], ones[512 * 4], exponent[8207 * 4], mantissa[8207 * 4 * 4];
static uint8_t window[8 * 40 * 4], floating_window[8 * 40 * 4];

int main(int argc, char **argv)
{
    if (argc != 2) return 2;
    uint64_t big = !strcmp(argv[1], "big");
    if (!vive_mpa_table_small(small, sizeof(small), ones, sizeof(ones), 0, big) ||
        !vive_mpa_table_escape(exponent, sizeof(exponent), mantissa, sizeof(mantissa), big) ||
        !vive_mpa_windows_mdct(window, sizeof(window), floating_window, sizeof(floating_window), big))
        return 1;
    if (fwrite(small, 1, sizeof(small), stdout) != sizeof(small) ||
        fwrite(exponent, 1, sizeof(exponent), stdout) != sizeof(exponent) ||
        fwrite(mantissa, 1, sizeof(mantissa), stdout) != sizeof(mantissa) ||
        fwrite(window, 1, sizeof(window), stdout) != sizeof(window))
        return 1;
    return fflush(stdout) != 0;
}
