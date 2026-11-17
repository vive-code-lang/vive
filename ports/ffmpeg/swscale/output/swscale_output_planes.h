/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_output.h>
#include <swscale_output_rows.h>

_Thread_local const SwsoOutput *ff_vive_sws_output_window;

static const uint8_t *swso_row(uint64_t rows, uint64_t tap)
{
    const uint8_t *row;
    memcpy(&row, (const uint8_t *)(uintptr_t)rows + tap * sizeof(row), sizeof(row));
    return row;
}

bool ff_vive_sws_output_sample(uint64_t rows, uint64_t tap, uint64_t x, uint64_t bytes, uint64_t *value)
{
    const uint8_t *sample = swso_row(rows, tap) + x * bytes;
    if (bytes == 2) {
        uint16_t v;
        memcpy(&v, sample, sizeof(v));
        *value = v;
    } else {
        uint32_t v;
        memcpy(&v, sample, sizeof(v));
        *value = v;
    }
    return true;
}

bool ff_vive_sws_output_row(uint64_t rows, uint64_t tap, uint64_t first, uint64_t count,
                           uint64_t bytes, uint64_t native_big, uint64_t coeff,
                           uint8_t *accum, size_t capacity)
{
    return vive_sws_out_add_tap(swso_row(rows, tap) + first * bytes, count * bytes,
                                accum, capacity, count, bytes, native_big, coeff);
}

/* Layout is the output left shift for integer samples, or 32 for binary32. */
static void swso_single(const void *src, void *dst, int width, int bits, int big, int layout)
{
    unsigned bytes = layout == 32 ? 4 : 2;
    av_assert0(vive_sws_out_plane_single(src, (size_t)width * (bits == 16 ? 4 : 2), NULL, 0,
                                        dst, (size_t)width * bytes, width, bits, big,
                                        HAVE_BIGENDIAN, 0, bytes, layout));
}

static void swso_filter(const int16_t *filter, int taps, const void *rows, uint8_t *dst, int width,
                        int bits, int big, int layout, int channels, const uint8_t *dither, int phase)
{
    uint32_t accum[64];
    unsigned bytes = layout == 32 ? 4 : bits == 8 ? 1 : 2;
    unsigned stride = channels * bytes;
    size_t span = width ? (size_t)(width - 1) * stride + bytes : 0;
    av_assert0(vive_sws_out_plane_rows((uintptr_t)rows, (const uint8_t *)filter, taps * sizeof(*filter),
                                      dither, dither ? 8 : 0, dst, span, (uint8_t *)accum, sizeof(accum),
                                      width, bits, big, HAVE_BIGENDIAN, phase, stride, layout));
}

static void swso_interleaved(const int16_t *filter, int taps, const void *u, const void *v,
                             uint8_t *dst, int width, int bits, int big, int layout,
                             int swapped, const uint8_t *dither)
{
    unsigned bytes = bits == 8 ? 1 : 2;
    swso_filter(filter, taps, u, dst + (swapped ? bytes : 0), width, bits, big, layout, 2, dither, 0);
    swso_filter(filter, taps, v, dst + (swapped ? 0 : bytes), width, bits, big, layout, 2, dither, 3);
}
