/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_FADE_MATH_H
#define VIVE_FFMPEG_FADE_MATH_H

#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

static inline double vfade_unpack(uint64_t bits)
{
    double value;
    memcpy(&value, &bits, sizeof value);
    return value;
}

static inline bool vfade_pack(double value, uint64_t *bits)
{
    memcpy(bits, &value, sizeof value);
    return true;
}

#define VFADE_UNARY(name) \
    static inline bool vfade_##name(uint64_t x, uint64_t *out) \
    { return vfade_pack(name(vfade_unpack(x)), out); }
VFADE_UNARY(sin)
VFADE_UNARY(cos)
VFADE_UNARY(asin)
VFADE_UNARY(acos)
VFADE_UNARY(log10)
VFADE_UNARY(exp)
VFADE_UNARY(cbrt)
#undef VFADE_UNARY

static inline bool vfade_pow(uint64_t x, uint64_t y, uint64_t *out)
{
    return vfade_pack(pow(vfade_unpack(x), vfade_unpack(y)), out);
}

#endif
