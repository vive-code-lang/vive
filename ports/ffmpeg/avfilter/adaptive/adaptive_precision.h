/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ADAPTIVE_PRECISION_H
#define VIVE_ADAPTIVE_PRECISION_H
#include <fenv.h>
#include "libavutil/avconfig.h"
#include "libavutil/float_dsp.h"
#include "libavutil/intfloat.h"
#include "adaptive_dot.h"
#include "adaptive_samples.h"

bool vad_probe_mac(uint64_t handle, const uint8_t *src, size_t src_bytes, uint8_t *dst,
                   size_t dst_bytes, uint64_t width, uint64_t gain)
{
    const AVFloatDSPContext *dsp = (const AVFloatDSPContext *)(uintptr_t)handle;
    int count = (int)(src_bytes / width);
    if (width == sizeof(float))
        dsp->vector_fmac_scalar((float *)dst, (const float *)src, av_int2float(gain), count);
    else
        dsp->vector_dmac_scalar((double *)dst, (const double *)src, av_int2double(gain), count);
    return true;
}

bool vad_probe_scale(uint64_t handle, uint8_t *data, size_t bytes, uint64_t width, uint64_t gain)
{
    const AVFloatDSPContext *dsp = (const AVFloatDSPContext *)(uintptr_t)handle;
    int count = (int)(bytes / width);
    if (width == sizeof(float))
        dsp->vector_fmul_scalar((float *)data, (const float *)data, av_int2float(gain), count);
    else
        dsp->vector_dmul_scalar((double *)data, (const double *)data, av_int2double(gain), count);
    return true;
}

static bool adaptive_dsp_profile(const AVFloatDSPContext *dsp, unsigned width, uint64_t *dot,
                                 uint64_t *mul, uint64_t *mac)
{
    if (width == sizeof(float) && vive_arm32_neon()) {
        *dot = 5;
        *mul = *mac = VIVE_DSP_ARM32_NEON_PROFILE;
        return true;
    }
    _Alignas(64) union { float f[16]; double d[16]; } src, dst;
    size_t bytes = 16 * width;
    fenv_t caller;
    fegetenv(&caller);
    fesetenv(FE_DFL_ENV);
    bool ok = adaptive_dot_profile(dsp, width, dot) &&
              vive_adaptive_mul_precision((uintptr_t)dsp, (uint8_t *)&src, bytes,
                                          width, AV_HAVE_BIGENDIAN, mul) &&
              vive_adaptive_mac_precision((uintptr_t)dsp, (uint8_t *)&src, bytes, (uint8_t *)&dst,
                                          bytes, width, AV_HAVE_BIGENDIAN, false, mac);
    fesetenv(&caller);
    return ok;
}
#endif
