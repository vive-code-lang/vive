/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "flac_vive.h"

/* Linked only into negative tests of the real decoder callback. */
bool vive_flac_frame(const uint8_t *src, size_t size, uint8_t *pcm, size_t capacity,
                     uint64_t channels, uint64_t rate, uint64_t bps, uint64_t max_block,
                     uint64_t *receipt)
{
    const char *mode = getenv("VIVE_FLAC_PROBE");
    fprintf(stderr, "Vive FLAC %s ch=%llu max=%llu\n", mode,
            (unsigned long long)channels, (unsigned long long)max_block);
    if (!strcmp(mode, "refuse"))
        return false;
    uint64_t consumed = !strcmp(mode, "zero") ? 0 : size + !strcmp(mode, "over");
    *receipt = (consumed << 32) | (capacity - !strcmp(mode, "short"));
    return true;
}
