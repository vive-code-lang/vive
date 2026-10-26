/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "flac_vive.h"

/* Linked only into negative tests of the real decoder callback. */
bool vive_flac_frame(const uint8_t *src, size_t size, uint8_t *pcm, size_t capacity,
                     uint64_t channels, uint64_t rate, uint64_t bps, uint64_t max_block,
                     uint64_t *pcm_bytes, uint64_t *consumed_bytes)
{
    const char *mode = getenv("VIVE_FLAC_PROBE");
    fprintf(stderr, "Vive FLAC %s ch=%llu max=%llu bps=%llu\n", mode,
            (unsigned long long)channels, (unsigned long long)max_block, (unsigned long long)bps);
    if (!strcmp(mode, "refuse"))
        return false;
    *pcm_bytes = capacity - !strcmp(mode, "short");
    *consumed_bytes = !strcmp(mode, "zero") ? 0 : size + !strcmp(mode, "over");
    if (!strcmp(mode, "wide-pcm"))
        *pcm_bytes += UINT64_C(1) << 32;
    if (!strcmp(mode, "wide-consumed"))
        *consumed_bytes += UINT64_C(1) << 32;
    return true;
}
