/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ADAPTIVE_DOT_H
#define VIVE_FFMPEG_ADAPTIVE_DOT_H
#include "config.h"
#include "adaptive.h"
#include "libavutil/cpu.h"
#include "libavutil/avconfig.h"
#include "libavutil/float_dsp.h"
#include "libavutil/intfloat.h"
#include "planar_cpu.h"

bool vad_probe_dot(uint64_t handle, const uint8_t *a, size_t a_bytes, const uint8_t *b, size_t b_bytes,
                   uint64_t count, uint64_t width, uint64_t *result)
{
    const AVFloatDSPContext *dsp = (const AVFloatDSPContext *)(uintptr_t)handle;
    if (width == sizeof(float))
        *result = av_float2int(dsp->scalarproduct_float((const float *)a, (const float *)b, count));
    else
        *result = av_double2int(dsp->scalarproduct_double((const double *)a, (const double *)b, count));
    return true;
}

static bool adaptive_dot_profile(const AVFloatDSPContext *dsp, unsigned width, uint64_t *profile)
{
    if (width == sizeof(float) && vive_arm32_neon()) {
        *profile = 5;
        return true;
    }
#if ARCH_RISCV && HAVE_RVV
    int flags = av_get_cpu_flags();
    int rvv = width == sizeof(float) ? AV_CPU_FLAG_RVV_F32 : AV_CPU_FLAG_RVV_F64;
    if ((flags & (AV_CPU_FLAG_RVB | rvv)) == (AV_CPU_FLAG_RVB | rvv)) {
        *profile = 8;
        return true;
    }
#endif
    _Alignas(64) union { float f[96]; double d[96]; } a, b;
    return vive_adaptive_dot_profile((uintptr_t)dsp, (uint8_t *)&a, 96 * width,
                                     (uint8_t *)&b, 96 * width, width, AV_HAVE_BIGENDIAN, profile);
}
#endif
