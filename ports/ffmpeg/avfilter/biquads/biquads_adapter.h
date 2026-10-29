/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_BIQUADS_LOCAL
#if defined(__clang__)
#pragma float_control(precise, on, push)
#elif defined(__GNUC__)
#pragma GCC push_options
#endif
#include VIVE_BIQUADS_LOCAL
#if defined(__clang__)
#pragma float_control(pop)
#elif defined(__GNUC__)
#pragma GCC pop_options
#endif
#else
#include <biquads.h>
#endif
#include "libavutil/intfloat.h"

/* Preserve NaN payloads without raising a comparison exception. */
static bool pass_is_nan(double value)
{
    return (av_double2int(value) & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000);
}

static bool pass_nonfinite_taps(const BiquadsContext *s, enum AVSampleFormat format)
{
    for (int i = 0; i < 3; i++) {
        if (format == AV_SAMPLE_FMT_FLTP) {
            if ((av_float2int(s->a_float[i]) & 0x7fffffff) >= 0x7f800000 ||
                (av_float2int(s->b_float[i]) & 0x7fffffff) >= 0x7f800000)
                return true;
        } else if ((av_double2int(s->a_double[i]) & UINT64_C(0x7fffffffffffffff)) >= UINT64_C(0x7ff0000000000000) ||
                   (av_double2int(s->b_double[i]) & UINT64_C(0x7fffffffffffffff)) >= UINT64_C(0x7ff0000000000000)) {
            return true;
        }
    }
    return false;
}

static void biquad_di_vive(BiquadsContext *s, const void *input, void *output, int len,
                           void *cache, int *clippings, int disabled)
{
    size_t bytes = (size_t)len * sizeof(double);
    const uint8_t *source = input == output ? NULL : input;
    if (!vive_biquad_di_f64(source, source ? bytes : 0, output, bytes, cache, 4 * sizeof(double),
                            av_double2int(s->a_double[1]), av_double2int(s->a_double[2]),
                            av_double2int(s->b_double[0]), av_double2int(s->b_double[1]),
                            av_double2int(s->b_double[2]), av_double2int(s->mix), disabled, HAVE_BIGENDIAN))
        biquad_dbl(s, input, output, len, cache, clippings, disabled);
}

static void pass_section_vive(BiquadsContext *s, const void *input, void *output, int len,
                                void *cache, int *clippings, int disabled)
{
    const uint8_t *source = input == output ? NULL : input;
    size_t bytes = (size_t)len * s->block_align;
    bool ok;
    if (s->block_align == sizeof(double))
        ok = vive_biquad_section_f64(source, source ? bytes : 0, output, bytes, cache, sizeof(double) * 4,
                                    (const uint8_t *)s->a_double, sizeof(s->a_double),
                                    (const uint8_t *)s->b_double, sizeof(s->b_double),
                                    av_double2int(s->mix), disabled, s->transform_type, HAVE_BIGENDIAN);
    else
        ok = vive_biquad_section_f32(source, source ? bytes : 0, output, bytes, cache, sizeof(float) * 4,
                                    (const uint8_t *)s->a_float, sizeof(s->a_float),
                                    (const uint8_t *)s->b_float, sizeof(s->b_float),
                                    av_float2int((float)s->mix), disabled, s->transform_type, HAVE_BIGENDIAN);
    if (!ok)
        s->native_filter(s, input, output, len, cache, clippings, disabled);
}

static void biquad_di_f32_vive(BiquadsContext *s, const void *input, void *output, int len,
                              void *cache, int *clippings, int disabled)
{
    size_t bytes = (size_t)len * sizeof(float);
    const uint8_t *source = input == output ? NULL : input;
    if (!vive_biquad_di_f32(source, source ? bytes : 0, output, bytes, cache, 4 * sizeof(float),
                            av_float2int(s->a_float[1]), av_float2int(s->a_float[2]),
                            av_float2int(s->b_float[0]), av_float2int(s->b_float[1]),
                            av_float2int(s->b_float[2]), av_float2int((float)s->mix), disabled, HAVE_BIGENDIAN))
        biquad_flt(s, input, output, len, cache, clippings, disabled);
}

static int pass_width(BiquadsContext *s, int quality, double angle, double gain, double *out)
{
    uint64_t word;
    if (!vive_biquad_width(quality, s->width_type, av_double2int(angle), av_double2int(s->frequency),
                                  av_double2int(s->width), av_double2int(gain), &word))
        return 0;
    *out = av_int2double(word);
    return 1;
}

static bool pass_shelf_beta(double gain, double *beta)
{
    uint64_t bits;
    if (!vive_biquad_shelf_beta(av_double2int(gain), &bits))
        return false;
    *beta = av_int2double(bits);
    return true;
}
