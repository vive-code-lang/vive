/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SBRDSP_ARM_ADAPTER_H
#define VIVE_FFMPEG_SBRDSP_ARM_ADAPTER_H
#include <vive_aac_sbrdsp.h>
#include <vive_aac_sbrdsp_arm.h>
#include "libavcodec/sbrdsp.h"
#include "libavutil/arm/cpu.h"
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"

static size_t sbr_arm_span(int64_t requested, int pairs)
{
    uint64_t count;
    av_assert0(vive_aac_sbrdsp_arm_span(requested, pairs, &count));
    return count;
}

static void sbr_arm_sum_bands(float *z)
{
    av_assert0(vive_aac_sbrdsp_arm_sum_bands((uint8_t *)z, 320 * sizeof(*z), HAVE_BIGENDIAN));
}

static float sbr_arm_sum(float (*x)[2], int n)
{
    uint64_t bits;
    size_t count = sbr_arm_span(n, 1);
    av_assert0(vive_aac_sbrdsp_arm_sum((const uint8_t *)x, count * sizeof(*x), HAVE_BIGENDIAN, &bits));
    return av_int2float(bits);
}

static void sbr_arm_neg(float *data)
{
    av_assert0(vive_aac_sbrdsp_neg_odd((uint8_t *)data, 64 * sizeof(*data), 0, HAVE_BIGENDIAN));
}
static void sbr_arm_pre(float *z)
{
    av_assert0(vive_aac_sbrdsp_pre_shuffle((uint8_t *)z, 128 * sizeof(*z), 0, HAVE_BIGENDIAN));
}
static void sbr_arm_post(float w[32][2], const float *z)
{
    av_assert0(vive_aac_sbrdsp_post_shuffle((uint8_t *)w, 32 * sizeof(*w),
                                            (const uint8_t *)z, 64 * sizeof(*z), 0, HAVE_BIGENDIAN));
}
static void sbr_arm_deint_neg(float *v, const float *src)
{
    av_assert0(vive_aac_sbrdsp_deint_neg((uint8_t *)v, 64 * sizeof(*v),
                                         (const uint8_t *)src, 64 * sizeof(*src), 0, HAVE_BIGENDIAN));
}
static void sbr_arm_butterfly(float *v, const float *a, const float *b)
{
    av_assert0(vive_aac_sbrdsp_arm_butterfly((uint8_t *)v, 128 * sizeof(*v),
                                              (const uint8_t *)a, 64 * sizeof(*a),
                                              (const uint8_t *)b, 64 * sizeof(*b), HAVE_BIGENDIAN));
}

static void sbr_arm_corr(const float x[40][2], float phi[3][2][2])
{
    av_assert0(vive_aac_sbrdsp_arm_corr((const uint8_t *)x, 40 * sizeof(*x),
                                        (uint8_t *)phi, 3 * sizeof(*phi), HAVE_BIGENDIAN));
}

static void sbr_arm_gain(float (*y)[2], const float (*x)[40][2], const float *gain, int n, intptr_t t)
{
    size_t count = sbr_arm_span(n, 0);
    av_assert0(vive_aac_sbrdsp_arm_hf_gain((uint8_t *)y, count * sizeof(*y),
                                           (const uint8_t *)x, count * sizeof(*x),
                                           (const uint8_t *)gain, count * sizeof(*gain), count, t, HAVE_BIGENDIAN));
}

static void sbr_arm_gen(float (*y)[2], const float (*x)[2], const float a[2], const float b[2],
                        float bw, int start, int end)
{
    size_t count = sbr_arm_span((int64_t)end - start, 1);
    av_assert0(vive_aac_sbrdsp_arm_hf_gen((uint8_t *)(y + start), count * sizeof(*y),
                                          (const uint8_t *)(x + start - 2), (count + 2) * sizeof(*x),
                                          (const uint8_t *)a, 2 * sizeof(*a), (const uint8_t *)b, 2 * sizeof(*b),
                                          av_float2int(bw), HAVE_BIGENDIAN));
}

static void sbr_arm_noise(float (*y)[2], const float *tone, const float *gain,
                          int noise, int kx, int n, int phase)
{
    size_t count = sbr_arm_span(n, 0);
    av_assert0(vive_aac_sbrdsp_arm_hf_noise((uint8_t *)y, count * sizeof(*y),
                                            (const uint8_t *)tone, count * sizeof(*tone),
                                            (const uint8_t *)gain, count * sizeof(*gain),
                                            (const uint8_t *)ff_sbr_noise_table, 512 * sizeof(*ff_sbr_noise_table),
                                            noise, kx, count, phase, HAVE_BIGENDIAN));
}

#define SBR_ARM_NOISE(phase) \
static void sbr_arm_noise_##phase(float (*y)[2], const float *s, const float *g, int noise, int kx, int n) \
{ sbr_arm_noise(y, s, g, noise, kx, n, phase); }
SBR_ARM_NOISE(0)
SBR_ARM_NOISE(1)
SBR_ARM_NOISE(2)
SBR_ARM_NOISE(3)
#undef SBR_ARM_NOISE

static void ff_sbrdsp_arm_surface(SBRDSPContext *s)
{
    uint64_t active;
    av_assert0(vive_aac_sbrdsp_arm_enabled(av_get_cpu_flags(), AV_CPU_FLAG_NEON, HAVE_NEON, &active));
    if (!active)
        return;
    s->sum64x5           = sbr_arm_sum_bands;
    s->sum_square        = sbr_arm_sum;
    s->neg_odd_64        = sbr_arm_neg;
    s->qmf_pre_shuffle   = sbr_arm_pre;
    s->qmf_post_shuffle  = sbr_arm_post;
    s->qmf_deint_neg     = sbr_arm_deint_neg;
    s->qmf_deint_bfly    = sbr_arm_butterfly;
    s->autocorrelate     = sbr_arm_corr;
    s->hf_g_filt         = sbr_arm_gain;
    s->hf_gen            = sbr_arm_gen;
    s->hf_apply_noise[0] = sbr_arm_noise_0;
    s->hf_apply_noise[1] = sbr_arm_noise_1;
    s->hf_apply_noise[2] = sbr_arm_noise_2;
    s->hf_apply_noise[3] = sbr_arm_noise_3;
}
#endif
