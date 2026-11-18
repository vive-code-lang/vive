/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_JPEGLS_DECODE_LOCAL
#include VIVE_JPEGLS_DECODE_LOCAL
#else
#include "jls_line_vive.h"
#endif

bool ff_vive_jls_row_left(uint64_t job, uint64_t *available)
{
    MJpegDecodeContext *s = (MJpegDecodeContext *)(uintptr_t)job;
    *available = get_bits_left(&s->gb) > 0;
    return true;
}

bool ff_vive_jls_row_bits(uint64_t job, uint64_t width, uint64_t *bits)
{
    MJpegDecodeContext *s = (MJpegDecodeContext *)(uintptr_t)job;
    *bits = width ? get_bits(&s->gb, width) : 0;
    return true;
}

bool ff_vive_jls_row_regular(uint64_t job, uint64_t q, uint64_t *bias, uint64_t *delta)
{
    MJpegDecodeContext *s = (MJpegDecodeContext *)(uintptr_t)job;
    *bias = (int64_t)s->jls_state->C[q];
    *delta = (int64_t)ls_get_code_regular(&s->gb, s->jls_state, q);
    return true;
}

bool ff_vive_jls_row_interrupt(uint64_t job, uint64_t kind, uint64_t exponent, uint64_t *delta)
{
    MJpegDecodeContext *s = (MJpegDecodeContext *)(uintptr_t)job;
    *delta = (int64_t)ls_get_code_runterm(&s->gb, s->jls_state, kind, exponent);
    return true;
}

static inline int ls_decode_line(JLSState *state, MJpegDecodeContext *s,
                                 void *last, void *dst, int edge, int w,
                                 int stride, int comp, int bits)
{
    const size_t unit = bits / 8;
    const size_t samples = w / stride;
    const size_t step = stride * unit;
    const size_t length = samples ? (samples - 1) * step + unit : 0;
    uint64_t index, status;

    if (!vive_jls_decode_line(last, length, dst, length, (uintptr_t)s, samples, step,
                              bits == 16, HAVE_BIGENDIAN, edge, state->near, state->T1,
                              state->T2, state->T3, state->maxval,
                              (uint64_t)state->range * state->twonear, state->run_index[comp],
                              &index, &status))
        return AVERROR_INVALIDDATA;
    state->run_index[comp] = index;
    if (status == 2)
        av_log(NULL, AV_LOG_ERROR, "run overflow\n");
    return status ? AVERROR_INVALIDDATA : 0;
}
