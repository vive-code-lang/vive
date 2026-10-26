/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Test-only object, replacing the Vive archive in a separate FFmpeg link. */
#include "qoi_vive.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static bool selected(const char *name)
{
    const char *mode = getenv("VIVE_QOI_PROBE");
    if (!mode || strcmp(mode, name)) return false;
    fprintf(stderr, "Vive QOI probe: %s\n", name);
    return true;
}

bool vive_qoi_header(const uint8_t *s, size_t n, uint64_t *out)
{
    if (selected("header-refuse")) return false;
    *out = ((uint64_t)3 << 32) | 2;
    return true;
}
bool vive_qoi_info(const uint8_t *s, size_t n, uint64_t *out)
{
    if (selected("info-refuse")) return false;
    *out = 4 << 8;
    return true;
}
bool vive_qoi_decode_frame(const uint8_t *s, size_t n, uint8_t *d, size_t cap,
                           uint64_t stride, uint64_t channels, uint64_t reverse, uint64_t *out)
{
    if (selected("decode-refuse")) return false;
    *out = selected("decode-short") ? 1 : 24;
    return true;
}
bool vive_qoi_encode_frame(const uint8_t *s, size_t n, uint8_t *d, size_t cap,
                           uint64_t w, uint64_t h, uint64_t stride, uint64_t channels,
                           uint64_t reverse, uint64_t space, uint64_t *out)
{
    if (selected("encode-refuse")) return false;
    if (selected("encode-short")) *out = 22;
    else if (selected("encode-overflow")) *out = cap + 1;
    else *out = 23;
    return true;
}
