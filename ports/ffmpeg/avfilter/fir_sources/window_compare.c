/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mathematics.h"
#include "libavfilter/window_func.h"

bool vive_fir_window(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

static int check_lengths(const int *lengths, size_t count)
{
    int errors = 0;
    size_t coefficients = 0;

    for (int kind = 0; kind < NB_WFUNC; kind++) {
        int failed = 0;
        for (size_t k = 0; k < count; k++) {
            int n = lengths[k];
            float *stock = malloc(n * sizeof(*stock)), overlap;
            uint8_t *actual = malloc(n * sizeof(*stock));
            uint32_t expected_overlap;
            generate_window_func(stock, n, kind, &overlap);
            memcpy(&expected_overlap, &overlap, 4);
            for (int big = 0; big <= 1; big++) {
                uint64_t result;
                if (!vive_fir_window(actual, n * sizeof(*stock), kind, big, &result))
                    return 2;
                if (result != expected_overlap)
                    errors++;
                for (int i = 0; i < n; i++) {
                    uint32_t w = 0, expected;
                    memcpy(&expected, &stock[i], 4);
                    for (unsigned j = 0; j < 4; j++)
                        w |= (uint32_t)actual[4 * i + j] << (8 * (big ? 3 - j : j));
                    if (w != expected) {
                        if (failed < 3)
                            fprintf(stderr, "kind %d length %d index %d big %d: expected %08x, got %08x\n",
                                    kind, n, i, big, expected, w);
                        failed++;
                    }
                }
                coefficients += n;
            }
            free(actual);
            free(stock);
        }
        if (failed)
            fprintf(stderr, "kind %d: %d differences\n", kind, failed);
        errors += failed;
    }
    printf("%d window kinds, %zu lengths, both byte orders, %zu coefficients, %d errors\n",
           NB_WFUNC, count, coefficients, errors);
    return errors != 0;
}


int main(void)
{
    static const int lengths[] = { 2, 3, 8, 9, 11, 16, 17, 31, 64, 129, 512, 1025, 2205, 8192, 32767, 65535 };
    static const int edge_lengths[] = { 3, 16, 31, 64, 128, 255, 512 };
    static const int modes[] = { FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    if (fesetround(FE_TONEAREST) || check_lengths(lengths, sizeof(lengths) / sizeof(*lengths)))
        return 1;
    for (size_t m = 0; m < sizeof(modes) / sizeof(*modes); ++m) {
        if (fesetround(modes[m]) || check_lengths(edge_lengths, sizeof(edge_lengths) / sizeof(*edge_lengths)))
            return 1;
    }
    return 0;
}
