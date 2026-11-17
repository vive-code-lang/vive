/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Compare the integral checked adaptation with the pinned decoder's double state.
 */
#include <stdio.h>
#include <stdbool.h>
#include <string.h>
#include "libavcodec/osq.c"

bool vive_osq_update_parameter(uint8_t *, size_t, uint64_t);

static int compare(OSQChannel *stock, uint8_t checked[48], int32_t value)
{
    update_stats(stock, value);
    unsigned expected = update_residue_parameter(stock);
    if (!vive_osq_update_parameter(checked, 48, (uint32_t)value) ||
        expected != AV_RL32(checked + 8) || stock->count != AV_RL32(checked + 36) ||
        stock->pos != checked[20] || (uint64_t)stock->sum != AV_RL64(checked + 40))
        return 1;
    for (int i = 0; i < 3; i++)
        if (stock->history[i] != AV_RL32(checked + 24 + i * 4))
            return 1;
    return 0;
}

int main(void)
{
    int rows = 0;
    /* Exercise every short-sum rounding boundary, the full frame count, and
     * exactly representable powers of two on both sides of a Rice transition. */
    for (unsigned scenario = 0; scenario < 66; scenario++) {
        OSQChannel stock = {0};
        uint8_t checked[48] = {0};
        unsigned count = scenario < 64 ? 160 : 65535;
        uint32_t random = 1;
        for (unsigned i = 0; i < count; i++) {
            int32_t n;
            if (scenario < 64)
                n = i % 7 == 0 ? (int32_t)scenario : 0;
            else if (scenario == 64) {
                unsigned bit = (i / 6) % 32;
                n = (int32_t)((1U << bit) + (i % 3) - 1);
                if (i & 1)
                    n = (int32_t)(0U - (uint32_t)n);
            } else {
                random = random * 1664525U + 1013904223U;
                n = random;
            }
            if (compare(&stock, checked, n)) {
                fprintf(stderr, "adaptive Rice differs at scenario %u sample %u\n", scenario, i);
                return 1;
            }
            rows++;
        }
    }
    printf("%d native adaptive Rice state updates agree\n", rows);
    return 0;
}
