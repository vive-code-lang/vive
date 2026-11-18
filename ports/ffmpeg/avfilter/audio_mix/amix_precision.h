/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AMIX_PRECISION_H
#define VIVE_AMIX_PRECISION_H
#include <fenv.h>
#include "libavutil/avconfig.h"
#include "libavutil/float_dsp.h"
#include "libavutil/intfloat.h"
#include "amix_samples.h"
#include "planar_cpu.h"

bool vam_probe_mac(uint64_t handle, const uint8_t *src, size_t src_bytes, uint8_t *dst, size_t dst_bytes,
                   uint64_t width, uint64_t gain)
{
    const AVFloatDSPContext *dsp = (const AVFloatDSPContext *)(uintptr_t)handle;
    int count = (int)(src_bytes / width);
    if (width == sizeof(float))
        dsp->vector_fmac_scalar((float *)dst, (const float *)src, av_int2float(gain), count);
    else
        dsp->vector_dmac_scalar((double *)dst, (const double *)src, av_int2double(gain), count);
    return true;
}

static bool amix_mac_profile(const AVFloatDSPContext *dsp, int wide, uint64_t *profile)
{
    _Alignas(64) union { float f[16]; double d[16]; } src, dst;
    size_t width = wide ? sizeof(double) : sizeof(float);
    bool probe_neon = !wide && vive_arm32_neon();
    fenv_t caller;
    /* Observe the kernel's payload choices even if the caller currently
     * requests a canonical NaN. Each media operation uses its caller's mode. */
    fegetenv(&caller);
    fesetenv(FE_DFL_ENV);
    if (probe_neon)
        fesetround(FE_UPWARD);
    bool ok = vive_amix_precision((uintptr_t)dsp, (uint8_t *)&src, width * 16, (uint8_t *)&dst,
                                  width * 16, width, AV_HAVE_BIGENDIAN, probe_neon, profile);
    fesetenv(&caller);
    return ok;
}
#endif
