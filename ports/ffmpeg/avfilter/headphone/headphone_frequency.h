/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HEADPHONE_FREQUENCY_H
#define VIVE_FFMPEG_HEADPHONE_FREQUENCY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vhf_transform(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_headphone_frequency(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                              uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                              uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif

#ifdef VIVE_HEADPHONE_IMPLEMENTATION
bool vhf_transform(uint8_t *in, size_t in_size, uint8_t *out, size_t out_size,
                   uint64_t raw, uint64_t ear, uint64_t inverse)
{
    AVFilterContext *ctx = (AVFilterContext *)(uintptr_t)raw;
    HeadphoneContext *s = ctx->priv;
    if (inverse)
        s->itx_fn[ear](s->ifft[ear], out, in, sizeof(AVComplexFloat));
    else
        s->tx_fn[ear](s->fft[ear], out, in, sizeof(AVComplexFloat));
    return true;
}

static int headphone_fast_convolute(AVFilterContext *ctx, void *arg, int ear, int nb_jobs)
{
    HeadphoneContext *s = ctx->priv;
    ThreadData *td = arg;
    int channels = td->in->ch_layout.nb_channels;
    int hrir_channels = s->nb_hrir_inputs == 1 ? ctx->inputs[1]->ch_layout.nb_channels : 2 * s->nb_hrir_inputs;
    size_t fft_bytes = (size_t)s->n_fft * sizeof(AVComplexFloat);
    size_t samples = td->in->nb_samples;
    uint64_t next, clips;
    if (!vive_headphone_frequency(td->in->data[0], samples * channels * sizeof(float),
                                  (uint8_t *)s->data_hrtf[ear], fft_bytes * hrir_channels,
                                  s->hrir_map, sizeof(s->hrir_map),
                                  td->out->data[0], samples * 2 * sizeof(float),
                                  (uint8_t *)td->ringbuffer[ear], s->buffer_length * sizeof(float),
                                  (uint8_t *)td->in_fft[ear], fft_bytes, (uint8_t *)td->out_fft[ear], fft_bytes,
                                  (uint8_t *)td->temp_afft[ear], fft_bytes,
                                  (uintptr_t)ctx, ear, channels, s->ir_len, td->write[ear], s->lfe_channel,
                                  av_float2int(s->gain_lfe), HAVE_BIGENDIAN, &next, &clips))
        return AVERROR_BUG;
    td->write[ear] = (int)next;
    td->n_clippings[ear] = (int)clips;
    return 0;
}
#endif
