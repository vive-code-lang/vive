/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare all SMPTE RDD 5 frequency pairs before the synchronized cache
 * publishes them. Both generators read the same pinned normative constants. */
#include <stdio.h>
#include "libavcodec/h274.c"
#include "vive_h274.h"

int main(void)
{
    int8_t stock[64][64], checked[64][64];
    uint8_t tmp[64 * 64 * 2];
    for (unsigned h = 0; h < 13; h++) {
        for (unsigned v = 0; v < 13; v++) {
            init_slice_c(stock, h, v);
            if (!vive_h274_pattern((uint8_t *)checked, sizeof(checked), tmp, sizeof(tmp),
                                   (const uint8_t *)Gaussian_LUT, sizeof(Gaussian_LUT),
                                   (const uint8_t *)R64T, sizeof(R64T), (const uint8_t *)Seed_LUT,
                                   sizeof(Seed_LUT), h, v, HAVE_BIGENDIAN) ||
                memcmp(stock, checked, sizeof(stock))) {
                fprintf(stderr, "H.274 grain pattern differs at %u,%u\n", h, v);
                return 1;
            }
        }
    }
    puts("169 patterns and 692224 grain bytes matched stock");
    return 0;
}
