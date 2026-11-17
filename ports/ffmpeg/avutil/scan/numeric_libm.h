/* SPDX-License-Identifier: MIT */
#ifndef VIVE_FFMPEG_SCAN_NUMERIC_LIBM_H
#define VIVE_FFMPEG_SCAN_NUMERIC_LIBM_H
#include <stdbool.h>
#include <stdint.h>
#include <math.h>
#include "libavutil/intfloat.h"

bool ff_vive_scan_zero(uint64_t negative, uint64_t *result);
bool ff_vive_scan_pow_limit(uint64_t *result);
bool ff_vive_scan_scalbn(uint64_t raw, uint64_t exponent, uint64_t *result);

bool ff_vive_scan_zero(uint64_t negative, uint64_t *result)
{
    return vive_ff_scan_signed_zero(negative, result);
}
bool ff_vive_scan_pow_limit(uint64_t *result)
{
    return vive_ff_scan_decimal_limit(result);
}
bool ff_vive_scan_scalbn(uint64_t raw, uint64_t exponent, uint64_t *result)
{
    *result = av_double2int(scalbn(av_int2double(raw), (int32_t)exponent));
    return true;
}
#endif
