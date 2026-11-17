/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "biquads.h"
#include "libavutil/intfloat.h"

static void pass_set_format(BiquadsContext *s, enum AVSampleFormat format)
{
    static ViveBiquadRow *const rows[] = {
        [AV_SAMPLE_FMT_S16P] = vive_biquad_row_s16, [AV_SAMPLE_FMT_S32P] = vive_biquad_row_s32,
        [AV_SAMPLE_FMT_FLTP] = vive_biquad_row_f32, [AV_SAMPLE_FMT_DBLP] = vive_biquad_row_f64,
    };
    s->checked_filter = rows[format];
    s->single = format == AV_SAMPLE_FMT_FLTP || format == AV_SAMPLE_FMT_S16P;
    s->block_align = av_get_bytes_per_sample(format);
}

static bool pass_filter_row(BiquadsContext *s, const uint8_t *input, uint8_t *output, size_t count,
                            uint8_t *cache, int *clippings, int disabled)
{
    size_t bytes = count * s->block_align;
    size_t width = s->single ? sizeof(float) : sizeof(double);
    const void *a = s->single ? (const void *)s->a_float : (const void *)s->a_double;
    const void *b = s->single ? (const void *)s->b_float : (const void *)s->b_double;
    uint64_t wet = s->single ? av_float2int((float)s->mix) : av_double2int(s->mix);
    const uint8_t *source = input == output ? NULL : input;
    uint64_t clipped;
    if (!s->checked_filter(source, source ? bytes : 0, output, bytes, cache, 4 * width,
                           a, 3 * width, b, 3 * width, wet, disabled, s->transform_type,
                           HAVE_BIGENDIAN, &clipped))
        return false;
    *clippings += clipped;
    return true;
}
