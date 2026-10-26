/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Test-only link replacement for the four external symbols in FFmpeg's pcm.o. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "vive_g711.h"

static bool probe(const char *name, size_t capacity, uint64_t *written)
{
    const char *mode = getenv("VIVE_G711_PROBE");
    fprintf(stderr, "Vive G.711 probe %s %s\n", name, mode);
    if (!strcmp(mode, "refuse"))
        return false;
    *written = capacity - 1;
    return true;
}

#define PROBE(name)                                                        \
    bool vive_##name(const uint8_t *src, size_t len, uint8_t *dst,         \
                     size_t capacity, uint64_t *written)                   \
    {                                                                      \
        return probe(#name, capacity, written);                            \
    }

PROBE(encode_alaw)
PROBE(decode_alaw)
PROBE(encode_mulaw)
PROBE(decode_mulaw)
