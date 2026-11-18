/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AAC_SBRDSP_AUTOCORR_ADAPTER_H
#define VIVE_FFMPEG_AAC_SBRDSP_AUTOCORR_ADAPTER_H
#include <vive_aac_sbrdsp.h>
#include "libavutil/avassert.h"

#if USE_FIXED
static SoftFloat sbr_sum_square_c(int (*x)[2], int n)
{
    uint64_t mant, exp;
    av_assert0(vive_aac_sbrdsp_sum_fixed((const uint8_t *)x, n * sizeof(*x), HAVE_BIGENDIAN, &mant, &exp));
    return (SoftFloat){ (int32_t)mant, (int32_t)exp };
}
static void sbr_autocorrelate_c(const int x[40][2], SoftFloat phi[3][2][2])
{
    av_assert0(vive_aac_sbrdsp_corr_fixed((const uint8_t *)x, 40 * sizeof(*x),
                                          (uint8_t *)phi, 3 * sizeof(*phi), HAVE_BIGENDIAN));
}
#else
static inline float vive_sbr_sum_square(float (*x)[2], int n, unsigned mode)
{
    uint64_t bits;
    av_assert0(vive_aac_sbrdsp_sum_float((const uint8_t *)x, n * sizeof(*x), mode, HAVE_BIGENDIAN, &bits));
    return av_int2float(bits);
}
static inline void vive_sbr_corr(const float x[40][2], float phi[3][2][2], unsigned mode)
{
    av_assert0(vive_aac_sbrdsp_corr_float((const uint8_t *)x, 40 * sizeof(*x),
                                          (uint8_t *)phi, 3 * sizeof(*phi), mode, HAVE_BIGENDIAN));
}
#define VIVE_SBR_REDUCTION(sum_name, corr_name, mode)                                 \
    static float sum_name(float (*x)[2], int n)                                       \
    { return vive_sbr_sum_square(x, n, mode); }                                       \
    static void corr_name(const float x[40][2], float phi[3][2][2])                   \
    { vive_sbr_corr(x, phi, mode); }
VIVE_SBR_REDUCTION(sbr_sum_square_c, sbr_autocorrelate_c, 0)
#if ARCH_AARCH64
VIVE_SBR_REDUCTION(sbr_sum_square_neon_checked, sbr_autocorrelate_neon_checked, 1)
#elif ARCH_X86
VIVE_SBR_REDUCTION(sbr_sum_square_sse_checked, sbr_autocorrelate_sse_checked, 2)
#endif
#undef VIVE_SBR_REDUCTION
#endif
#endif
