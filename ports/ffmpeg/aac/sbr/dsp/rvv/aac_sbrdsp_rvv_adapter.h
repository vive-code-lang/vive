/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <aac_sbrdsp_rvv.h>
#include <vive_aac_sbrdsp.h>
#include <vive_aac_sbrdsp_rvv.h>
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#include "libavutil/intfloat.h"

static void sbr_rvv_bands(float *z)
{
    av_assert0(vive_aac_sbrdsp_sum_bands((uint8_t *)z, 5 * 64 * sizeof(*z), 0, 0, HAVE_BIGENDIAN));
}

static float sbr_rvv_sum(float (*x)[2], int n)
{
    size_t bytes = n * sizeof(*x);
    /* m8 holds eight vector registers. A short input uses only its live lanes. */
    size_t work_bytes = FFMIN(bytes, 8 * ff_get_rv_vlenb());
    uint8_t *work = __builtin_alloca(work_bytes);
    uint64_t bits;
    av_assert0(vive_aac_sbrdsp_rvv_sum((const uint8_t *)x, bytes, work, work_bytes, &bits));
    return av_int2float((uint32_t)bits);
}

static void sbr_rvv_corr(const float x[40][2], float phi[3][2][2])
{
    float lanes[5][37];
    av_assert0(vive_aac_sbrdsp_rvv_corr((const uint8_t *)x, 40 * sizeof(*x),
                                         (uint8_t *)phi, 3 * sizeof(*phi),
                                         (uint8_t *)lanes, sizeof(lanes)));
}

static void sbr_rvv_gen(float (*dest)[2], const float (*src)[2],
                        const float a[2], const float b[2], float bw, int start, int end)
{
    size_t n = end - start;
    av_assert0(vive_aac_sbrdsp_rvv_gen((uint8_t *)(dest + start), n * sizeof(*dest),
                                        (const uint8_t *)(src + start - 2), (n + 2) * sizeof(*src),
                                        (const uint8_t *)a, 2 * sizeof(*a),
                                        (const uint8_t *)b, 2 * sizeof(*b),
                                        av_float2int(bw), n, HAVE_BIGENDIAN));
}

static void sbr_rvv_gain(float (*dest)[2], const float (*src)[40][2],
                         const float *gain, int count, intptr_t time)
{
    av_assert0(vive_aac_sbrdsp_hf_gain_float((uint8_t *)dest, count * sizeof(*dest),
                                             (const uint8_t *)src, count * sizeof(*src),
                                             (const uint8_t *)gain, count * sizeof(*gain),
                                             count, time, HAVE_BIGENDIAN));
}

static void sbr_rvv_noise(float (*y)[2], const float *tone, const float *gain,
                          int noise, int kx, int n, unsigned phase)
{
    av_assert0(vive_aac_sbrdsp_rvv_noise((uint8_t *)y, n * sizeof(*y),
                                          (const uint8_t *)tone, n * sizeof(*tone),
                                          (const uint8_t *)gain, n * sizeof(*gain),
                                          (const uint8_t *)ff_sbr_noise_table, 512 * sizeof(*ff_sbr_noise_table),
                                          noise, kx, n, phase, HAVE_BIGENDIAN));
}
#define SBR_RVV_NOISE(phase) \
static void sbr_rvv_noise_##phase(float (*y)[2], const float *tone, const float *gain, \
                                  int noise, int kx, int n) \
{ sbr_rvv_noise(y, tone, gain, noise, kx, n, phase); }
SBR_RVV_NOISE(0)
SBR_RVV_NOISE(1)
SBR_RVV_NOISE(2)
SBR_RVV_NOISE(3)
#undef SBR_RVV_NOISE

av_cold void ff_sbrdsp_rvv_surface(SBRDSPContext *c)
{
    int flags = av_get_cpu_flags();
    int f32 = !!(flags & AV_CPU_FLAG_RVV_F32);
    int bitmanip = !!(flags & AV_CPU_FLAG_RVB);
    size_t width = f32 && bitmanip ? ff_get_rv_vlenb() : 0;
    uint64_t correlation, common, noise;
    av_assert0(vive_aac_sbrdsp_rvv_select(f32, bitmanip, width,
                                          &correlation, &common, &noise));
    if (correlation)
        c->autocorrelate = sbr_rvv_corr;
    if (common) {
        c->sum64x5 = sbr_rvv_bands;
        c->sum_square = sbr_rvv_sum;
        c->hf_gen = sbr_rvv_gen;
        c->hf_g_filt = sbr_rvv_gain;
    }
    if (noise) {
        c->hf_apply_noise[0] = sbr_rvv_noise_0;
        c->hf_apply_noise[1] = sbr_rvv_noise_1;
        c->hf_apply_noise[2] = sbr_rvv_noise_2;
        c->hf_apply_noise[3] = sbr_rvv_noise_3;
    }
}

av_cold void ff_sbrdsp_init_riscv(SBRDSPContext *c)
{
    ff_sbrdsp_rvv_surface(c);
}
