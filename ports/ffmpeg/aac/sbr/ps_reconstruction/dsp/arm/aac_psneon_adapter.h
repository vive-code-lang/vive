/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_psneon.h>
#include "libavutil/avassert.h"
#include "libavutil/common.h"

enum PSNEONOperation { PSNEON_VECTOR, PSNEON_FILTER, PSNEON_INTERPOLATE };

static size_t psneon_count(int n, enum PSNEONOperation op)
{
    uint64_t count;
    av_assert0(vive_aac_psneon_count((int64_t)n, op, ARCH_ARM, &count));
    return count;
}

static void psneon_energy(float *dst, const float (*src)[2], int n)
{
    size_t count = psneon_count(n, PSNEON_VECTOR);
    av_assert0(vive_aac_psneon_energy((uint8_t *)dst, count * sizeof(*dst),
                                      (const uint8_t *)src, count * sizeof(*src), count, ARCH_ARM, HAVE_BIGENDIAN));
}

static void psneon_scale(float (*dst)[2], float (*src)[2], float *gain, int n)
{
    size_t count = psneon_count(n, PSNEON_VECTOR);
    av_assert0(vive_aac_psneon_scale((uint8_t *)dst, count * sizeof(*dst),
                                     (const uint8_t *)src, count * sizeof(*src),
                                     (const uint8_t *)gain, count * sizeof(*gain), count, ARCH_ARM, HAVE_BIGENDIAN));
}

static void psneon_filter(float (*out)[2], float (*in)[2], const float (*filter)[8][2],
                          ptrdiff_t stride, int n)
{
    float folded[6][5];
    size_t count = psneon_count(n, PSNEON_FILTER);
    ptrdiff_t last = (ptrdiff_t)(count - 1) * stride, first = FFMIN(last, 0);
    size_t span = FFMAX(last, 0) - first + 1;
    av_assert0(vive_aac_psneon_filter((uint8_t *)(out + first), span * sizeof(*out),
                                      (uint8_t *)folded, sizeof(folded),
                                      (const uint8_t *)in, 13 * sizeof(*in),
                                      (const uint8_t *)filter, count * sizeof(*filter),
                                      -first, (int64_t)stride, count, ARCH_ARM, HAVE_BIGENDIAN));
}

static void psneon_deinterleave(float out[2][38][64], float (*in)[32][2], int start, int slots)
{
    av_assert0(vive_aac_psneon_deinterleave((uint8_t *)out, 2 * sizeof(*out),
                                            (const uint8_t *)in, 64 * sizeof(*in), start, slots));
}

static void psneon_interpolate(float (*left)[2], float (*right)[2],
                               float h[2][4], float step[2][4], int n, int phase)
{
    float work[12];
    size_t count = psneon_count(n, PSNEON_INTERPOLATE);
    av_assert0(vive_aac_psneon_interpolate((uint8_t *)left, count * sizeof(*left),
                                           (uint8_t *)right, count * sizeof(*right),
                                           (uint8_t *)work, sizeof(work),
                                           (const uint8_t *)h, 2 * sizeof(*h),
                                           (const uint8_t *)step, 2 * sizeof(*step),
                                           phase, count, ARCH_ARM, HAVE_BIGENDIAN));
}

static void psneon_stereo(float (*l)[2], float (*r)[2], float h[2][4], float step[2][4], int n)
{
    psneon_interpolate(l, r, h, step, n, 0);
}

static void psneon_stereo_phase(float (*l)[2], float (*r)[2], float h[2][4], float step[2][4], int n)
{
    psneon_interpolate(l, r, h, step, n, 1);
}

#if ARCH_ARM
av_cold void ff_psdsp_init_arm(PSDSPContext *s)
#else
av_cold void ff_psdsp_init_aarch64(PSDSPContext *s)
#endif
{
    uint64_t common, planar, complex_phase;
    av_assert0(vive_aac_psneon_select(av_get_cpu_flags(), AV_CPU_FLAG_NEON, HAVE_NEON, ARCH_ARM,
                                      &common, &planar, &complex_phase));
    if (common) {
        s->add_squares           = psneon_energy;
        s->mul_pair_single       = psneon_scale;
        s->hybrid_analysis       = psneon_filter;
        s->stereo_interpolate[0] = psneon_stereo;
    }
    if (planar)
        s->hybrid_synthesis_deint = psneon_deinterleave;
    if (complex_phase)
        s->stereo_interpolate[1] = psneon_stereo_phase;
}
