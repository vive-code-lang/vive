/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ima_vive.h"

/* Linked in place of the checked archive in a separate FFmpeg executable. */
bool vive_decode_ima_wav_plane(const uint8_t *src, size_t size, uint8_t *dst, size_t capacity,
                               uint64_t channels, uint64_t channel, uint64_t *written)
{
    const char *mode = getenv("VIVE_IMA_PROBE_MODE");
    uint64_t selected = strtoull(getenv("VIVE_IMA_PROBE_CHANNEL"), NULL, 10);
    fprintf(stderr, "Vive IMA plane %llu/%llu %s\n", (unsigned long long)channel,
            (unsigned long long)channels, mode);
    if (channel == selected && !strcmp(mode, "refuse"))
        return false;
    memset(dst, 0, capacity);
    *written = channel == selected ? capacity - 1 : capacity;
    return true;
}
