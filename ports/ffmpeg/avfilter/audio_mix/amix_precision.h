/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AMIX_PRECISION_H
#define VIVE_AMIX_PRECISION_H
#include <fenv.h>
#include "libavutil/common.h"
#include "libavutil/float_dsp.h"
#include "libavutil/intfloat.h"

/* FFmpeg selects both fused and separately rounded multiply-add kernels at
 * runtime. Measure the negotiated precision once, independently of CPU names
 * and build flags: (1 + e)^2 - (1 + 2e) retains e^2 only when fused. */
static int amix_fused(const AVFloatDSPContext *dsp, int wide)
{
    fenv_t saved;
    int fused;
    feholdexcept(&saved);
    if (wide) {
        _Alignas(64) double src[16], dst[16];
        for (int i = 0; i < 16; ++i) {
            src[i] = 0x1.0000000000001p0;
            dst[i] = -0x1.0000000000002p0;
        }
        dsp->vector_dmac_scalar(dst, src, src[0], 16);
        fused = dst[0] == 0x1p-104;
    } else {
        _Alignas(64) float src[16], dst[16];
        for (int i = 0; i < 16; ++i) {
            src[i] = 0x1.000002p0f;
            dst[i] = -0x1.000004p0f;
        }
        dsp->vector_fmac_scalar(dst, src, src[0], 16);
        fused = dst[0] == 0x1p-46f;
    }
    fesetenv(&saved);
    return fused;
}
#endif
