/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AIIR_SAMPLE_ADAPTER_H
#define VIVE_FFMPEG_AIIR_SAMPLE_ADAPTER_H

#include "sample_api.h"
#include "libavutil/intfloat.h"

static bool aiir_samples(AVFilterContext *ctx, AVFrame *in, AVFrame *out, int ch)
{
    AudioIIRContext *s = ctx->priv;
    IIRChannel *state = &s->iir[ch];
    uint8_t *dst = out->extended_data[ch];
    const uint8_t *src = in == out ? NULL : in->extended_data[ch];
    size_t size = (size_t)in->nb_samples * av_get_bytes_per_sample(s->sample_format);
    size_t readable = src ? size : 0;
    size_t a_size = (size_t)state->nb_ab[0] * sizeof(double);
    size_t b_size = (size_t)state->nb_ab[1] * sizeof(double);
    const uint8_t *a = (const uint8_t *)state->ab[0], *b = (const uint8_t *)state->ab[1];
    uint8_t *history = (uint8_t *)state->cache[0];
    uint64_t dry = av_double2int(s->dry_gain), wet = av_double2int(s->wet_gain);
    uint64_t gain = av_double2int(state->g), mix = av_double2int(s->mix), clips;
    bool ok;

    if (s->format == -2) {
        ok = vive_aiir_lattice_row(src, readable, a, a_size, b, b_size,
                                   dst, size, history, b_size + sizeof(double),
                                   s->precision, HAVE_BIGENDIAN, dry, wet, gain, mix, &clips);
    } else if (s->process == 0) {
        ok = vive_aiir_direct_row(src, readable, a, a_size, b, b_size, dst, size,
                                  history, a_size, (uint8_t *)state->cache[1], b_size,
                                  s->precision, HAVE_BIGENDIAN, dry, wet, gain, mix, &clips);
    } else {
        size_t sections = ((size_t)FFMAX(state->nb_ab[0], state->nb_ab[1]) + 1) / 2;
        ok = vive_aiir_sos_row(src, readable, dst, size, (uint8_t *)state->biquads,
                               sections * sizeof(*state->biquads), s->precision, HAVE_BIGENDIAN,
                               s->process == 2, dry, wet, gain, mix, av_double2int(state->fir), &clips);
    }
    if (ok)
        state->clippings += (int)clips;
    return ok;
}
#endif
