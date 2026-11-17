/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "windows_io.h"
#include <math.h>
#include <string.h>

static float from32(uint64_t raw)
{
    uint32_t bits = raw;
    float x;
    memcpy(&x, &bits, sizeof(x));
    return x;
}
static uint64_t bits32(float x)
{
    uint32_t bits;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}
static double from64(uint64_t raw)
{
    double x;
    memcpy(&x, &raw, sizeof(x));
    return x;
}
static uint64_t bits64(double x)
{
    uint64_t bits;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

#define FIR_UNARY(width, name, host) \
bool vfir_##name##width(uint64_t raw, uint64_t *out) \
{ *out = bits##width(host(from##width(raw))); return true; }
FIR_UNARY(32, sin, sinf)
FIR_UNARY(32, cos, cosf)
FIR_UNARY(64, sin, sin)
FIR_UNARY(64, cos, cos)
FIR_UNARY(64, exp, exp)
FIR_UNARY(64, cosh, cosh)
FIR_UNARY(64, sqrt, sqrt)
bool vfir_pow32(uint64_t x, uint64_t y, uint64_t *out)
{
    *out = bits32(powf(from32(x), from32(y)));
    return true;
}
