/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CELP_PROBE_VALUES_H
#define VIVE_CELP_PROBE_VALUES_H
#include <stdint.h>
#include "libavutil/intfloat.h"

static uint32_t vive_celp_probe_bits(uint32_t *state)
{
    static const uint32_t values[] = {
        0, 0x3f800001, 0x3f7ffffe, 0x7f800000, 0x7fc00201, 0xffc00042, 0x7f800101, 0xffa00103
    };
    *state ^= *state << 13;
    *state ^= *state >> 17;
    *state ^= *state << 5;
    return values[*state & 7];
}
#endif
