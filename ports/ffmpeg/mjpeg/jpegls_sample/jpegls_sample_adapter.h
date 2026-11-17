/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_JPEGLS_SAMPLE_LOCAL
#include VIVE_JPEGLS_SAMPLE_LOCAL
#else
#include "jpegls_sample_vive.h"
#endif

bool ff_vive_jls_bits(uint64_t job, uint64_t width, uint64_t *value)
{
    MJpegDecodeContext *s = (MJpegDecodeContext *)(uintptr_t)job;
    if (get_bits_left(&s->gb) < (int)width)
        return false;
    *value = width ? get_bits(&s->gb, width) : 0;
    return true;
}

bool ff_vive_jls_regular(uint64_t job, uint64_t context, uint64_t *bias, uint64_t *error)
{
    MJpegDecodeContext *s = (MJpegDecodeContext *)(uintptr_t)job;
    JLSState *state = s->jls_state;
    int delta;
    if (get_bits_left(&s->gb) <= 0)
        return false;
    *bias = (int64_t)state->C[context];
    delta = ls_get_code_regular(&s->gb, state, context);
    if (delta == -0x10000 || get_bits_left(&s->gb) < 0)
        return false;
    *error = (int64_t)delta;
    return true;
}

bool ff_vive_jls_interrupt(uint64_t job, uint64_t exponent, uint64_t *error)
{
    MJpegDecodeContext *s = (MJpegDecodeContext *)(uintptr_t)job;
    int delta;
    if (get_bits_left(&s->gb) <= 0)
        return false;
    delta = ls_get_code_runterm(&s->gb, s->jls_state, 0, exponent);
    if (delta == -0x10000 || get_bits_left(&s->gb) < 0)
        return false;
    *error = (int64_t)delta;
    return true;
}

#if !defined(CONFIG_LIBVIVE_JPEGLS_DECODE) || !CONFIG_LIBVIVE_JPEGLS_DECODE
static int jls_decode_sample_rows(MJpegDecodeContext *s, JLSState *state,
                                  const uint8_t *zero, int *decoded_height)
{
    uint8_t *row = s->picture_ptr->data[0];
    const uint8_t *previous = zero;
    uint64_t size, edge = 0, run_index = 0;
    const int stride = s->picture_ptr->linesize[0];
    if (!vive_jls_sample_layout(s->nb_components, s->bits, s->width, stride, &size)) {
        avpriv_report_missing_feature(s->avctx, "Sample interleaved image layout");
        return AVERROR_PATCHWELCOME;
    }
    for (int y = 0; y < s->height; y++) {
        int restart, ret = ff_mjpeg_handle_restart(s, &restart);
        if (ret < 0)
            return ret;
        if (restart) {
            ff_jpegls_init_state(state);
            run_index = edge = 0;
            previous = zero;
        }
        if (!vive_jls_sample_line(previous, size, row, size, (uintptr_t)s, edge, state->near,
                                  state->T1, state->T2, state->T3, state->maxval,
                                  (uint64_t)state->range * state->twonear, run_index, &run_index))
            return AVERROR_INVALIDDATA;
        edge = AV_RL24(previous);
        previous = row;
        row += stride;
        *decoded_height = y + 1;
    }
    return 0;
}
#endif
