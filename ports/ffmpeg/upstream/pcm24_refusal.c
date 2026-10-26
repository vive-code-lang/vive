/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Replaces the two exported names only in a separately linked test binary.
 * With no fault selected the original, separately named checked body runs. */
#include "pcm24_vive.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef bool (*Transform)(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);

bool checked_decode_s24be(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool checked_encode_s24be(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);

static bool probe(const char *name, Transform checked, const uint8_t *src, size_t size,
                  uint8_t *dst, size_t cap, uint64_t *written)
{
    const char *stage = getenv("VIVE_PCM24_STAGE");
    const char *fault = stage && !strcmp(stage, name) ? getenv("VIVE_PCM24_FAULT") : NULL;
    fprintf(stderr, "PCM24-CALL %s %zu %zu\n", name, size, cap);
    if (fault) {
        fprintf(stderr, "PCM24-FAULT %s %s\n", name, fault);
        if (!strcmp(fault, "refuse")) return false;
    }
    if (!checked(src, size, dst, cap, written)) return false;
    if (fault && !strcmp(fault, "short")) --*written;
    return true;
}

bool vive_decode_s24be(const uint8_t *src, size_t size, uint8_t *dst, size_t cap, uint64_t *written)
{
    return probe("decode", checked_decode_s24be, src, size, dst, cap, written);
}

bool vive_encode_s24be(const uint8_t *src, size_t size, uint8_t *dst, size_t cap, uint64_t *written)
{
    return probe("encode", checked_encode_s24be, src, size, dst, cap, written);
}
