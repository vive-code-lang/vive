/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "flac_encode_vive.h"

/* Separate negative-test link of the real FFmpeg encoder object. */
bool vive_flac_encode_frame(const uint8_t *pcm, size_t size, uint8_t *packet, size_t capacity,
                            uint64_t channels, uint64_t rate, uint64_t samples, uint64_t number,
                            uint64_t *pcm_bytes, uint64_t *frame_bytes)
{
    const char *mode = getenv("VIVE_FLAC_ENCODE_PROBE");
    fprintf(stderr, "Vive FLAC encode %llu ch=%llu n=%llu mode=%s\n",
            (unsigned long long)number, (unsigned long long)channels, (unsigned long long)samples, mode);
    if (!strcmp(mode, "refuse"))
        return false;
    *pcm_bytes = size - !strcmp(mode, "short");
    *frame_bytes = !strcmp(mode, "zero") ? 0 : (uint64_t)capacity + 1;
    if (!strcmp(mode, "tiny"))
        *frame_bytes = 1;
    if (!strcmp(mode, "wide-pcm")) {
        *pcm_bytes = (UINT64_C(1) << 32) + size;
        *frame_bytes = capacity;
    }
    return true;
}
