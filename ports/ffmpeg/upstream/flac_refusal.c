/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "flac_vive.h"

/* Linked only into negative tests of the real decoder callback. */
bool vive_flac_decode_body(const uint8_t *src, size_t size, uint8_t *pcm, size_t capacity,
                           uint64_t channels, uint64_t bps, uint64_t block,
                           uint64_t assignment, uint64_t first, uint64_t crc_mode,
                           uint64_t buggy, uint64_t packing, uint64_t *pcm_bytes, uint64_t *consumed_bytes,
                           uint64_t *crc_action, uint64_t *overread, uint64_t *issue,
                           uint64_t *first_arg, uint64_t *second_arg)
{
    const char *mode = getenv("VIVE_FLAC_PROBE");
    fprintf(stderr, "Vive FLAC %s ch=%llu block=%llu bps=%llu\n", mode,
            (unsigned long long)channels, (unsigned long long)block, (unsigned long long)bps);
    if (!strcmp(mode, "refuse"))
        return false;
    *pcm_bytes = capacity - !strcmp(mode, "short");
    *consumed_bytes = !strcmp(mode, "zero") ? 0 : size + !strcmp(mode, "over");
    *crc_action = *overread = *issue = *first_arg = *second_arg = 0;
    if (!strcmp(mode, "wide-pcm"))
        *pcm_bytes += UINT64_C(1) << 32;
    if (!strcmp(mode, "wide-consumed"))
        *consumed_bytes += UINT64_C(1) << 32;
    return true;
}
