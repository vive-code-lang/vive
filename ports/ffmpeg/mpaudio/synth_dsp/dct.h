/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_SYNTH_DCT_H
#define VIVE_MPA_SYNTH_DCT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "vive_mpa_scalar_order.h"

bool vive_mp3_dct32_fixed(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t *);
bool vive_mp3_dct32_float(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t *);
bool vive_mp3_dct32_host(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t *);

static inline bool vive_mpa_fixed_dct(int *out, const int *band)
{
    uint8_t scratch[128];
    uint64_t count;
    return vive_mp3_dct32_fixed((const uint8_t *)band, 128, (uint8_t *)out, 128,
                                scratch, sizeof(scratch), HAVE_BIGENDIAN, &count);
}

static inline bool vive_mpa_float_dct(float *out, const float *band, int profile)
{
    uint8_t scratch[128];
    uint64_t count;
    if (HAVE_BIGENDIAN || profile < 0)
        return false;
    return vive_mp3_dct32_float((const uint8_t *)band, 128, (uint8_t *)out, 128,
                                scratch, sizeof(scratch), profile, &count) ||
           vive_mp3_dct32_host((const uint8_t *)band, 128, (uint8_t *)out, 128,
                               scratch, sizeof(scratch), profile, &count);
}
#endif
