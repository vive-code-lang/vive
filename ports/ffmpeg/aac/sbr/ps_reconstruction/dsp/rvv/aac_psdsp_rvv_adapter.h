/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_psdsp.h>
#include <vive_aac_psdsp_rvv.h>
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#include "libavutil/riscv/cpu.h"

static void ps_rvv_energy(float *dst, const float (*src)[2], int n)
{
    av_assert0(vive_aac_psdsp_rvv_energy((uint8_t *)dst, n * sizeof(*dst),
                                         (const uint8_t *)src, n * sizeof(*src), n, HAVE_BIGENDIAN));
}

static void ps_rvv_scale(float (*dst)[2], float (*src)[2], float *gain, int n)
{
    av_assert0(vive_aac_psdsp_scale_float((uint8_t *)dst, n * sizeof(*dst),
                                          (const uint8_t *)src, n * sizeof(*src),
                                          (const uint8_t *)gain, n * sizeof(*gain), n, HAVE_BIGENDIAN));
}

static void ps_rvv_filter(float (*out)[2], float (*in)[2], const float (*filter)[8][2],
                          ptrdiff_t stride, int n)
{
    float pairs[6][4];
    ptrdiff_t last = n > 0 ? (n - 1) * stride : 0;
    ptrdiff_t first = FFMIN(last, 0);
    size_t span = FFMAX(last, 0) - first + 1;
    av_assert0(vive_aac_psdsp_filter_rvv((uint8_t *)(out + first), span * sizeof(*out),
                                         (uint8_t *)pairs, sizeof(pairs),
                                         (const uint8_t *)in, 13 * sizeof(*in),
                                         (const uint8_t *)filter, n * sizeof(*filter),
                                         -first, stride, n, HAVE_BIGENDIAN));
}

static void ps_rvv_interleave(float (*out)[32][2], float qmf[2][38][64], int start, int n)
{
    av_assert0(vive_aac_psdsp_interleave((uint8_t *)out, 64 * sizeof(*out),
                                         (const uint8_t *)qmf, 2 * sizeof(*qmf), start, n));
}

static void ps_rvv_deinterleave(float qmf[2][38][64], float (*in)[32][2], int start, int n)
{
    av_assert0(vive_aac_psdsp_deinterleave((uint8_t *)qmf, 2 * sizeof(*qmf),
                                           (const uint8_t *)in, 64 * sizeof(*in), start, n));
}

static void ps_rvv_interpolate(float (*l)[2], float (*r)[2], float h[2][4], float step[2][4], int n)
{
    size_t lanes = 2 * ff_get_rv_vlenb() / sizeof(float);
    av_assert0(vive_aac_psdsp_rvv_interpolate((uint8_t *)l, n * sizeof(*l),
                                              (uint8_t *)r, n * sizeof(*r),
                                              (const uint8_t *)h, 2 * sizeof(*h),
                                              (const uint8_t *)step, 2 * sizeof(*step),
                                              lanes, n, HAVE_BIGENDIAN));
}

static void ps_rvv_install(PSDSPContext *dsp, int flags)
{
    uint64_t mask;
    av_assert0(vive_aac_psdsp_rvv_select(!!(flags & AV_CPU_FLAG_RVV_I32), !!(flags & AV_CPU_FLAG_RVV_F32),
                                         !!(flags & AV_CPU_FLAG_RVV_I64), !!(flags & AV_CPU_FLAG_RVB), &mask));
    if (mask & 1) dsp->add_squares = ps_rvv_energy;
    if (mask & 2) dsp->mul_pair_single = ps_rvv_scale;
    if (mask & 4) dsp->hybrid_analysis = ps_rvv_filter;
    if (mask & 8) dsp->hybrid_analysis_ileave = ps_rvv_interleave;
    if (mask & 16) dsp->hybrid_synthesis_deint = ps_rvv_deinterleave;
    if (mask & 32) dsp->stereo_interpolate[0] = ps_rvv_interpolate;
}
