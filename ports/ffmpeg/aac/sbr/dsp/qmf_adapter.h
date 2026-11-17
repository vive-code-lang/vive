/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_sbrdsp.h>

static void sbr_neg_odd_64_c(INTFLOAT *x)
{
    vive_aac_sbrdsp_neg_odd((uint8_t *)x, 64 * sizeof(*x), USE_FIXED, HAVE_BIGENDIAN);
}
static void sbr_qmf_pre_shuffle_c(INTFLOAT *z)
{
    vive_aac_sbrdsp_pre_shuffle((uint8_t *)z, 128 * sizeof(*z), USE_FIXED, HAVE_BIGENDIAN);
}
static void sbr_qmf_post_shuffle_c(INTFLOAT w[32][2], const INTFLOAT *z)
{
    vive_aac_sbrdsp_post_shuffle((uint8_t *)w, 32 * sizeof(*w),
                                (const uint8_t *)z, 64 * sizeof(*z), USE_FIXED, HAVE_BIGENDIAN);
}
static void sbr_qmf_deint_neg_c(INTFLOAT *v, const INTFLOAT *src)
{
    vive_aac_sbrdsp_deint_neg((uint8_t *)v, 64 * sizeof(*v), (const uint8_t *)src, 64 * sizeof(*src),
                             USE_FIXED, HAVE_BIGENDIAN);
}
static void sbr_qmf_deint_bfly_c(INTFLOAT *v, const INTFLOAT *a, const INTFLOAT *b)
{
    vive_aac_sbrdsp_deint_bfly((uint8_t *)v, 128 * sizeof(*v),
                              (const uint8_t *)a, 64 * sizeof(*a), (const uint8_t *)b, 64 * sizeof(*b),
                              USE_FIXED, HAVE_BIGENDIAN);
}
static void sbr_sum64x5_c(INTFLOAT *z)
{
    vive_aac_sbrdsp_sum_bands((uint8_t *)z, 5 * 64 * sizeof(*z), USE_FIXED, 0, HAVE_BIGENDIAN);
}
#if !USE_FIXED && ARCH_X86 && HAVE_X86ASM
static void sbr_sum64x5_sse_checked(float *z)
{
    vive_aac_sbrdsp_sum_bands((uint8_t *)z, 5 * 64 * sizeof(*z), 0, 1, HAVE_BIGENDIAN);
}
#endif
