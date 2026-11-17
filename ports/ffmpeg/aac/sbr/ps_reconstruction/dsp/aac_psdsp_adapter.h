/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <string.h>
#include <vive_aac_psdsp.h>
#include "libavutil/avassert.h"
#include "libavutil/common.h"

#if USE_FIXED
#define PSDSP_ROOT(name) vive_aac_psdsp_##name##_fixed
#else
#define PSDSP_ROOT(name) vive_aac_psdsp_##name##_float
#endif

static void ps_add_squares_c(INTFLOAT *restrict dst, const INTFLOAT (*src)[2], int n)
{
    av_assert0(PSDSP_ROOT(energy)((uint8_t *)dst, n * sizeof(*dst),
                                  (const uint8_t *)src, n * sizeof(*src), n, HAVE_BIGENDIAN));
}

static void ps_mul_pair_single_c(INTFLOAT (*restrict dst)[2], INTFLOAT (*src)[2],
                                 INTFLOAT *gain, int n)
{
    av_assert0(PSDSP_ROOT(scale)((uint8_t *)dst, n * sizeof(*dst),
                                 (const uint8_t *)src, n * sizeof(*src),
                                 (const uint8_t *)gain, n * sizeof(*gain), n, HAVE_BIGENDIAN));
}

static void ps_hybrid_analysis_c(INTFLOAT (*restrict out)[2], INTFLOAT (*in)[2],
                                 const INTFLOAT (*filter)[8][2], ptrdiff_t stride, int n)
{
    INTFLOAT pairs[6][4];
    ptrdiff_t last = n > 0 ? (n - 1) * stride : 0;
    ptrdiff_t first = FFMIN(last, 0);
    size_t span = FFMAX(last, 0) - first + 1;
    av_assert0(PSDSP_ROOT(filter)((uint8_t *)(out + first), span * sizeof(*out),
                                  (uint8_t *)pairs, sizeof(pairs),
                                  (const uint8_t *)in, 13 * sizeof(*in),
                                  (const uint8_t *)filter, n * sizeof(*filter),
                                  -first, stride, n, HAVE_BIGENDIAN));
}

static void ps_hybrid_analysis_ileave_c(INTFLOAT (*restrict out)[32][2],
                                        INTFLOAT qmf[2][38][64], int channel, int len)
{
    av_assert0(vive_aac_psdsp_interleave((uint8_t *)out, 64 * sizeof(*out),
                                         (const uint8_t *)qmf, 2 * sizeof(*qmf),
                                         channel, len));
}

static void ps_hybrid_synthesis_deint_c(INTFLOAT qmf[2][38][64],
                                        INTFLOAT (*restrict in)[32][2], int channel, int len)
{
    av_assert0(vive_aac_psdsp_deinterleave((uint8_t *)qmf, 2 * sizeof(*qmf),
                                           (const uint8_t *)in, 64 * sizeof(*in),
                                           channel, len));
}

static void ps_decorrelate_c(INTFLOAT (*out)[2], INTFLOAT (*delay)[2],
                             INTFLOAT (*history)[PS_QMF_TIME_SLOTS + PS_MAX_AP_DELAY][2],
                             const INTFLOAT phi[2], const INTFLOAT (*phase)[2],
                             const INTFLOAT *gain, INTFLOAT slope, int len)
{
    uint32_t value;
    memcpy(&value, &slope, sizeof(value));
    av_assert0(PSDSP_ROOT(decorrelate)((uint8_t *)out, len * sizeof(*out),
                                       (uint8_t *)history, PS_AP_LINKS * sizeof(*history),
                                       (const uint8_t *)delay, len * sizeof(*delay),
                                       (const uint8_t *)phi, 2 * sizeof(*phi),
                                       (const uint8_t *)phase, PS_AP_LINKS * sizeof(*phase),
                                       (const uint8_t *)gain, len * sizeof(*gain),
                                       value, len, HAVE_BIGENDIAN));
}

static void psdsp_interpolate(INTFLOAT (*left)[2], INTFLOAT (*right)[2],
                              INTFLOAT h[2][4], INTFLOAT step[2][4], int len, int phase)
{
    INTFLOAT coeff[2][4];
    av_assert0(PSDSP_ROOT(interpolate)((uint8_t *)left, len * sizeof(*left),
                                       (uint8_t *)right, len * sizeof(*right),
                                       (uint8_t *)coeff, sizeof(coeff),
                                       (const uint8_t *)h, 2 * sizeof(*h),
                                       (const uint8_t *)step, 2 * sizeof(*step),
                                       phase, len, HAVE_BIGENDIAN));
}

static void ps_stereo_interpolate_c(INTFLOAT (*l)[2], INTFLOAT (*r)[2],
                                    INTFLOAT h[2][4], INTFLOAT step[2][4], int len)
{
    psdsp_interpolate(l, r, h, step, len, 0);
}

static void ps_stereo_interpolate_ipdopd_c(INTFLOAT (*l)[2], INTFLOAT (*r)[2],
                                           INTFLOAT h[2][4], INTFLOAT step[2][4], int len)
{
    psdsp_interpolate(l, r, h, step, len, 1);
}

#undef PSDSP_ROOT
