/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_psdsp_x86.h>
#include <vive_aac_psdsp.h>
#include "libavutil/avassert.h"
#include "libavutil/common.h"

/* The SSE energy and gain loops operate on groups of four complex samples,
 * including the last padded group. The layout kernels always move 32 slots. */
static void ps_x86_energy(float *restrict dst, const float (*src)[2], int n)
{
    size_t count = FFALIGN(FFMAX(n, 1), 4);
    av_assert0(vive_aac_psdsp_energy_x86((uint8_t *)dst, count * sizeof(*dst),
                                           (const uint8_t *)src, count * sizeof(*src), count, 0));
}

static void ps_x86_scale(float (*restrict dst)[2], float (*src)[2], float *gain, int n)
{
    size_t count = FFALIGN(FFMAX(n, 1), 4);
    av_assert0(vive_aac_psdsp_scale_float((uint8_t *)dst, count * sizeof(*dst),
                                          (const uint8_t *)src, count * sizeof(*src),
                                          (const uint8_t *)gain, count * sizeof(*gain), count, 0));
}

static void ps_x86_interleave(float (*restrict bands)[32][2], float qmf[2][38][64], int k, int len)
{
    av_assert0(vive_aac_psdsp_interleave((uint8_t *)bands, 64 * sizeof(*bands),
                                         (const uint8_t *)qmf, 2 * sizeof(*qmf), k, 32));
}

static void ps_x86_deinterleave(float qmf[2][38][64], float (*restrict bands)[32][2], int k, int len)
{
    av_assert0(vive_aac_psdsp_deinterleave((uint8_t *)qmf, 2 * sizeof(*qmf),
                                           (const uint8_t *)bands, 64 * sizeof(*bands), k, 32));
}

static void ps_x86_hybrid(float (*dst)[2], float (*src)[2], const float (*filter)[8][2],
                          ptrdiff_t stride, int n, int fused)
{
    float work[32];
    size_t count = FFMAX(n, 1);
    ptrdiff_t last = ((ptrdiff_t)count - 1) * stride;
    ptrdiff_t first = FFMIN(last, 0);
    size_t span = FFMAX(last, 0) - first + 1;
    av_assert0(vive_aac_psdsp_x86_filter((uint8_t *)(dst + first), span * sizeof(*dst),
                                         (uint8_t *)work, sizeof(work),
                                         (const uint8_t *)src, 13 * sizeof(*src),
                                         (const uint8_t *)filter, count * sizeof(*filter),
                                         -first, stride, count, fused));
}

static void ps_x86_filter_sse(float (*restrict dst)[2], float (*src)[2],
                              const float (*filter)[8][2], ptrdiff_t stride, int n)
{
    ps_x86_hybrid(dst, src, filter, stride, n, 0);
}

static void ps_x86_filter_fma3(float (*restrict dst)[2], float (*src)[2],
                               const float (*filter)[8][2], ptrdiff_t stride, int n)
{
    ps_x86_hybrid(dst, src, filter, stride, n, 1);
}

static void ps_x86_mix(float (*l)[2], float (*r)[2], float h[2][4],
                       float step[2][4], int n, int phase)
{
    float coeff[2][4];
    size_t count = FFMAX(n, 1);
    av_assert0(vive_aac_psdsp_interpolate_x86((uint8_t *)l, count * sizeof(*l),
                                                (uint8_t *)r, count * sizeof(*r),
                                                (uint8_t *)coeff, sizeof(coeff),
                                                (const uint8_t *)h, 2 * sizeof(*h),
                                                (const uint8_t *)step, 2 * sizeof(*step),
                                                phase, count, 0));
}

static void ps_x86_stereo(float (*l)[2], float (*r)[2], float h[2][4], float step[2][4], int n)
{
    ps_x86_mix(l, r, h, step, n, 0);
}

static void ps_x86_stereo_phase(float (*l)[2], float (*r)[2], float h[2][4], float step[2][4], int n)
{
    ps_x86_mix(l, r, h, step, n, 1);
}

av_cold void ff_psdsp_init_x86(PSDSPContext *s)
{
    int flags = av_get_cpu_flags();
    uint64_t energy, pairs, scatter, filter, stereo;
    av_assert0(vive_aac_psdsp_x86_select(EXTERNAL_SSE(flags), EXTERNAL_SSE3(flags),
                                         EXTERNAL_SSE4(flags), EXTERNAL_FMA3(flags),
                                         &energy, &pairs, &scatter, &filter, &stereo));
    if (energy)
        s->add_squares = ps_x86_energy;
    if (pairs) {
        s->mul_pair_single = ps_x86_scale;
        s->hybrid_analysis_ileave = ps_x86_interleave;
    }
    if (scatter)
        s->hybrid_synthesis_deint = ps_x86_deinterleave;
    if (filter)
        s->hybrid_analysis = filter == 2 ? ps_x86_filter_fma3 : ps_x86_filter_sse;
    if (stereo) {
        s->stereo_interpolate[0] = ps_x86_stereo;
        s->stereo_interpolate[1] = ps_x86_stereo_phase;
    }
}
