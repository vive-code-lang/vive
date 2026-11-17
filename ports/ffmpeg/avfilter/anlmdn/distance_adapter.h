/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ANLMDN_DISTANCE_ADAPTER_H
#define VIVE_FFMPEG_ANLMDN_DISTANCE_ADAPTER_H
#include "distance.h"
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/cpu.h"
#include "libavutil/x86/cpu.h"
#endif

static int vn_anlmdn_sse(void)
{
#if ARCH_X86 && HAVE_X86ASM
    return !!EXTERNAL_SSE(av_get_cpu_flags());
#else
    return 0;
#endif
}

static float vn_distance_window(const float *a, const float *b, ptrdiff_t radius, int sse)
{
    size_t width = (size_t)radius * 2 + 1, bytes = width * sizeof(float);
    uint64_t bits;
    av_assert0(vive_anlmdn_distance_windows((const uint8_t *)(a - radius), bytes,
                                            (const uint8_t *)(b - radius), bytes,
                                            width, sse, HAVE_BIGENDIAN, &bits));
    return av_int2float((uint32_t)bits);
}

static float vn_distance_scalar(const float *a, const float *b, ptrdiff_t radius)
{
    return vn_distance_window(a, b, radius, 0);
}

static float vn_distance_sse(const float *a, const float *b, ptrdiff_t radius)
{
    return vn_distance_window(a, b, radius, 1);
}

static void vn_distance_cache(float *cache, const float *f, ptrdiff_t count,
                              ptrdiff_t radius, ptrdiff_t i, ptrdiff_t j)
{
    size_t samples = (size_t)(i + 1 > j + count ? i + 1 : j + count) + (size_t)radius * 2;
    av_assert0(vive_anlmdn_cache((const uint8_t *)(f - radius), samples * sizeof(float),
                                 (uint8_t *)cache, count * sizeof(float), 0, count, radius,
                                 i, j, HAVE_BIGENDIAN));
}

void ff_anlmdn_init(AudioNLMDNDSPContext *dsp)
{
    dsp->compute_distance_ssd = vn_anlmdn_sse() ? vn_distance_sse : vn_distance_scalar;
    dsp->compute_cache = vn_distance_cache;
}
#endif
