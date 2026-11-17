/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "surround.h"
#include "libavutil/intfloat.h"

#define VSR_UNARY(name)                                                     \
    bool vsr_##name(uint64_t x, uint64_t *result)                           \
    {                                                                       \
        *result = av_float2int(name(av_int2float(x)));                      \
        return true;                                                        \
    }
#define VSR_BINARY(name)                                                    \
    bool vsr_##name(uint64_t x, uint64_t y, uint64_t *result)               \
    {                                                                       \
        *result = av_float2int(name(av_int2float(x), av_int2float(y)));      \
        return true;                                                        \
    }
VSR_UNARY(sinf)
VSR_UNARY(cosf)
VSR_UNARY(tanf)
VSR_UNARY(sqrtf)
VSR_BINARY(atan2f)
VSR_BINARY(hypotf)
VSR_BINARY(powf)
VSR_BINARY(fminf)
VSR_BINARY(fmaxf)
#undef VSR_UNARY
#undef VSR_BINARY

bool vsr_sincosf(uint64_t angle, uint64_t *sin_bits, uint64_t *cos_bits)
{
    float value = av_int2float(angle);
    *sin_bits = av_float2int(sinf(value));
    *cos_bits = av_float2int(cosf(value));
    return true;
}

static AVFilterContext *vsr_ctx(uint64_t raw)
{
    return (AVFilterContext *)(uintptr_t)raw;
}

static AVFrame *vsr_frame(uint64_t raw)
{
    return (AVFrame *)(uintptr_t)raw;
}

#include "surround_setup.h"
#include "surround_frame_io.h"
