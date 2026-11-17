/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_sbrdsp.h>
#include "libavutil/intfloat.h"
#include "libavutil/log.h"

static void sbr_hf_gen_mode(INTFLOAT (*dest)[2], const INTFLOAT (*src)[2],
                            const INTFLOAT a[2], const INTFLOAT b[2],
                            INTFLOAT bw, int start, int end, unsigned mode)
{
    /* A nonempty window borrows the two complex samples before start. */
    const size_t n = end > start ? end - start : 0;
    if (n) {
        dest += start;
        src += start - 2;
    } else {
        start = end = 0;
    }
#if USE_FIXED
    vive_aac_sbrdsp_hf_gen_fixed((uint8_t *)dest, n * sizeof(*dest),
                                 (const uint8_t *)src, n ? (n + 2) * sizeof(*src) : 0,
                                 (const uint8_t *)a, 2 * sizeof(*a), (const uint8_t *)b, 2 * sizeof(*b),
                                 (uint32_t)bw, start, end, HAVE_BIGENDIAN);
#else
    vive_aac_sbrdsp_hf_gen_float((uint8_t *)dest, n * sizeof(*dest),
                                 (const uint8_t *)src, n ? (n + 2) * sizeof(*src) : 0,
                                 (const uint8_t *)a, 2 * sizeof(*a), (const uint8_t *)b, 2 * sizeof(*b),
                                 av_float2int(bw), start, end, mode, HAVE_BIGENDIAN);
#endif
}

static void sbr_hf_g_filt_c(INTFLOAT (*dst)[2], const INTFLOAT (*src)[40][2],
                            const AAC_FLOAT *gains, int n, intptr_t t)
{
#if USE_FIXED
#define SBR_DSP_GAIN vive_aac_sbrdsp_hf_gain_fixed
#else
#define SBR_DSP_GAIN vive_aac_sbrdsp_hf_gain_float
#endif
    SBR_DSP_GAIN((uint8_t *)dst, n * sizeof(*dst), (const uint8_t *)src, n * sizeof(*src),
                 (const uint8_t *)gains, n * sizeof(*gains), n, t, HAVE_BIGENDIAN);
#undef SBR_DSP_GAIN
}

static void sbr_hf_noise_mode(INTFLOAT (*y)[2], const AAC_FLOAT *s, const AAC_FLOAT *g,
                              int noise, int kx, int n, unsigned phase, unsigned mode)
{
    const uint8_t *table = (const uint8_t *)AAC_RENAME(ff_sbr_noise_table);
#if USE_FIXED
    uint64_t failed, shift;
    vive_aac_sbrdsp_hf_noise_fixed((uint8_t *)y, n * sizeof(*y),
                                   (const uint8_t *)s, n * sizeof(*s), (const uint8_t *)g, n * sizeof(*g),
                                   table, 512 * sizeof(*ff_sbr_noise_table_fixed), noise, kx, n, phase,
                                   HAVE_BIGENDIAN, &failed, &shift);
    if (failed)
        av_log(NULL, AV_LOG_ERROR, "Overflow in sbr_hf_apply_noise, shift=%d\n", (int)shift);
#else
    vive_aac_sbrdsp_hf_noise_float((uint8_t *)y, n * sizeof(*y),
                                   (const uint8_t *)s, n * sizeof(*s), (const uint8_t *)g, n * sizeof(*g),
                                   table, 512 * sizeof(*ff_sbr_noise_table), noise, kx, n, phase, mode,
                                   HAVE_BIGENDIAN);
#endif
}

#define SBR_PHASE(name, phase, mode) \
    static void name(INTFLOAT (*y)[2], const AAC_FLOAT *s, const AAC_FLOAT *g, int noise, int kx, int n) \
    { sbr_hf_noise_mode(y, s, g, noise, kx, n, phase, mode); }
#define SBR_GEN(name, mode) \
    static void name(INTFLOAT (*y)[2], const INTFLOAT (*x)[2], const INTFLOAT a[2], const INTFLOAT b[2], \
                     INTFLOAT bw, int start, int end) \
    { sbr_hf_gen_mode(y, x, a, b, bw, start, end, mode); }
SBR_GEN(sbr_hf_gen_c, 0)
SBR_PHASE(sbr_hf_apply_noise_0, 0, 0)
SBR_PHASE(sbr_hf_apply_noise_1, 1, 0)
SBR_PHASE(sbr_hf_apply_noise_2, 2, 0)
SBR_PHASE(sbr_hf_apply_noise_3, 3, 0)
#if !USE_FIXED && (ARCH_AARCH64 || (ARCH_X86 && HAVE_X86ASM))
#if ARCH_AARCH64
#define SBR_FLOAT_PROFILE 1
#else
#define SBR_FLOAT_PROFILE 2
#endif
SBR_GEN(sbr_hf_gen_cpu, SBR_FLOAT_PROFILE)
SBR_PHASE(sbr_hf_noise_cpu0, 0, SBR_FLOAT_PROFILE)
SBR_PHASE(sbr_hf_noise_cpu1, 1, SBR_FLOAT_PROFILE)
SBR_PHASE(sbr_hf_noise_cpu2, 2, SBR_FLOAT_PROFILE)
SBR_PHASE(sbr_hf_noise_cpu3, 3, SBR_FLOAT_PROFILE)
#undef SBR_FLOAT_PROFILE
#endif
#undef SBR_GEN
#undef SBR_PHASE
