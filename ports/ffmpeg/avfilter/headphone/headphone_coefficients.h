/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEADPHONE_COEFFICIENTS_H
#define VIVE_HEADPHONE_COEFFICIENTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_headphone_coefficients(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_headphone_ir_samples(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool vhc_geometry(uint64_t, uint64_t, uint64_t, uint64_t);
bool vhc_transform_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vhc_missing_transform(uint64_t, uint64_t);
bool vhc_allocate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vhc_response_length(uint64_t, uint64_t, uint64_t *);
bool vhc_consume(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vhc_channel_index(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vhc_map_channel(uint64_t, uint64_t, uint64_t);
bool vhc_load_pair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vhc_transform(uint64_t, uint64_t, uint64_t);
bool vhc_release_frame(uint64_t);
bool vhc_ready(uint64_t);
#endif

#if defined(VIVE_HEADPHONE_IMPLEMENTATION) && !defined(VIVE_HEADPHONE_COEFFICIENTS_IMPL)
#define VIVE_HEADPHONE_COEFFICIENTS_IMPL
#include "libavutil/intfloat.h"

typedef struct HeadphoneIRInput {
    AVFilterContext *ctx;
    AVFilterLink *signal;
    AVFrame *frame;
} HeadphoneIRInput;

static HeadphoneIRInput *vhc_input(uint64_t host)
{
    return (HeadphoneIRInput *)(uintptr_t)host;
}

static HeadphoneContext *vhc_context(uint64_t host)
{
    return vhc_input(host)->ctx->priv;
}

bool vhc_geometry(uint64_t host, uint64_t aligned, uint64_t ring, uint64_t fft)
{
    HeadphoneContext *s = vhc_context(host);
    s->air_len = aligned;
    s->buffer_length = ring;
    s->n_fft = fft;
    return true;
}

bool vhc_transform_init(uint64_t host, uint64_t inverse, uint64_t ear, uint64_t fft,
                        uint64_t *status, uint64_t *live)
{
    HeadphoneContext *s = vhc_context(host);
    AVTXContext **tx = inverse ? &s->ifft[ear] : &s->fft[ear];
    av_tx_fn *fn = inverse ? &s->itx_fn[ear] : &s->tx_fn[ear];
    float scale = 1.f;
    *status = (int64_t)av_tx_init(tx, fn, AV_TX_FLOAT_FFT, inverse, fft, &scale, 0);
    *live = *tx != NULL;
    return true;
}

bool vhc_missing_transform(uint64_t host, uint64_t fft)
{
    av_log(vhc_input(host)->ctx, AV_LOG_ERROR, "Unable to create FFT contexts of size %d.\n", (int)fft);
    return true;
}

bool vhc_allocate(uint64_t host, uint64_t bank, uint64_t ear, uint64_t count, uint64_t width,
                  uint64_t *present)
{
    HeadphoneContext *s = vhc_context(host);
    if (bank == 4)
        count += vhp_time_extra(s->time_mode, count);
    void *ptr = av_calloc(count, width);
    switch (bank) {
    case 0: s->ringbuffer[ear] = ptr; break;
    case 1: s->out_fft[ear] = ptr; break;
    case 2: s->in_fft[ear] = ptr; break;
    case 3: s->temp_afft[ear] = ptr; break;
    case 4: s->temp_src[ear] = ptr; break;
    case 5: s->data_ir[ear] = ptr; break;
    case 6: s->data_hrtf[ear] = ptr; break;
    }
    *present = ptr != NULL;
    return true;
}

bool vhc_response_length(uint64_t host, uint64_t input, uint64_t *frames)
{
    *frames = vhc_context(host)->hrir_in[input].ir_len;
    return true;
}

bool vhc_consume(uint64_t host, uint64_t input, uint64_t frames, uint64_t *status)
{
    HeadphoneIRInput *ir = vhc_input(host);
    *status = (int64_t)ff_inlink_consume_samples(ir->ctx->inputs[input + 1], frames, frames, &ir->frame);
    return true;
}

bool vhc_channel_index(uint64_t host, uint64_t multi, uint64_t ordinal, uint64_t *index)
{
    HeadphoneContext *s = vhc_context(host);
    const AVChannelLayout *layout = multi ? &vhc_input(host)->signal->ch_layout : &s->map_channel_layout;
    /* Packed HRIR streams can contain more pairs than the map can represent. */
    *index = ordinal < FF_ARRAY_ELEMS(s->mapping)
           ? (int64_t)av_channel_layout_index_from_channel(layout, s->mapping[ordinal]) : -1;
    return true;
}

bool vhc_map_channel(uint64_t host, uint64_t ordinal, uint64_t index)
{
    vhc_context(host)->hrir_map[ordinal] = index;
    return true;
}

bool vhc_load_pair(uint64_t host, uint64_t frames, uint64_t channels, uint64_t lane,
                   uint64_t frequency, uint64_t gain, uint64_t span, uint64_t start)
{
    HeadphoneContext *s = vhc_context(host);
    AVFrame *frame = vhc_input(host)->frame;
    uint8_t *left  = frequency ? (uint8_t *)s->in_fft[0] : (uint8_t *)s->data_ir[0];
    uint8_t *right = frequency ? (uint8_t *)s->in_fft[1] : (uint8_t *)s->data_ir[1];
    size_t size = (size_t)frame->nb_samples * frame->ch_layout.nb_channels * sizeof(float);
    return vive_headphone_ir_samples(frame->extended_data[0], size, left, span, right, span,
                                     frames, channels, lane, frequency, gain, start, HAVE_BIGENDIAN);
}

bool vhc_transform(uint64_t host, uint64_t ear, uint64_t base)
{
    HeadphoneContext *s = vhc_context(host);
    s->tx_fn[0](s->fft[0], s->data_hrtf[ear] + base, s->in_fft[ear], sizeof(AVComplexFloat));
    return true;
}

bool vhc_release_frame(uint64_t host)
{
    av_frame_free(&vhc_input(host)->frame);
    return true;
}

bool vhc_ready(uint64_t host)
{
    vhc_context(host)->have_hrirs = 1;
    return true;
}

static bool vhp_gain(float gain, int channels, float lfe, float *result);

static int convert_coeffs(AVFilterContext *ctx, AVFilterLink *inlink)
{
    HeadphoneContext *s = ctx->priv;
    HeadphoneIRInput input = { .ctx = ctx, .signal = inlink };
    int channels = ctx->inputs[0]->ch_layout.nb_channels;
    int first_channels = s->nb_hrir_inputs ? ctx->inputs[1]->ch_layout.nb_channels : 0;
    float gain;
    uint64_t status;
    if (!vhp_gain(s->gain, channels, 0.f, &gain) ||
        !vive_headphone_coefficients((uintptr_t)&input, s->ir_len, s->size, channels,
                                     s->nb_hrir_inputs, first_channels,
                                     s->hrir_fmt == HRIR_MULTI, s->type == FREQUENCY_DOMAIN,
                                     av_float2int(gain), AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
#endif
