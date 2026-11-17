/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "equalizer.h"
#include "libavutil/intfloat.h"

static AVFilterContext *vseq_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static SuperEqualizerContext *vseq_state(uint64_t ctx) { return vseq_ctx(ctx)->priv; }
static AVFrame *vseq_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vseq_init_tx(uint64_t ctx, uint64_t inverse, uint64_t size, uint64_t *result)
{
    SuperEqualizerContext *s = vseq_state(ctx);
    float scale = 1.f;
    *result = av_tx_init(inverse ? &s->irdft : &s->rdft, inverse ? &s->itx_fn : &s->tx_fn,
                         AV_TX_FLOAT_RDFT, inverse, size, &scale, 0);
    return true;
}

bool vseq_sizes(uint64_t ctx, uint64_t window, uint64_t size)
{
    SuperEqualizerContext *s = vseq_state(ctx);
    s->winlen = window;
    s->tabsize = size;
    return true;
}

bool vseq_allocate(uint64_t ctx, uint64_t bank, uint64_t samples, uint64_t *present)
{
    SuperEqualizerContext *s = vseq_state(ctx);
    float **banks[] = { &s->ires, &s->irest, &s->fsamples, &s->fsamples_out };
    *banks[bank] = av_calloc(samples, sizeof(float));
    *present = *banks[bank] != NULL;
    return true;
}

bool vseq_weights(uint64_t ctx)
{
    SuperEqualizerContext *s = vseq_state(ctx);
    uint64_t alpha, norm;
    if (!vive_super_eq_weights((uint8_t *)s->fact, sizeof(s->fact), HAVE_BIGENDIAN, &alpha, &norm))
        return false;
    s->kernel_alpha = av_int2float(alpha);
    s->iza = av_int2float(norm);
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    uint64_t status;
    return vive_super_eq_init((uintptr_t)ctx, AVERROR(ENOMEM), &status) ? (int)(int64_t)status : AVERROR_BUG;
}

static int config_input(AVFilterLink *link)
{
    SuperEqualizerContext *s = link->dst->priv;
    s->out = ff_get_audio_buffer(link, s->tabsize);
    return s->out ? 0 : AVERROR(ENOMEM);
}

static int config_output(AVFilterLink *link)
{
    SuperEqualizerContext *s = link->src->priv;
    if (!vive_super_eq_kernels((uint8_t *)s->irest, (size_t)s->tabsize * sizeof(float),
                               (const uint8_t *)s->fact, sizeof(s->fact), (const uint8_t *)s->gains,
                               sizeof(s->gains), (const uint8_t *)bands, sizeof(bands), link->sample_rate,
                               s->winlen, av_float2int(s->kernel_alpha), av_float2int(s->iza), HAVE_BIGENDIAN))
        return AVERROR_BUG;
    s->tx_fn(s->rdft, s->ires, s->irest, sizeof(float));
    return 0;
}

bool vseq_output_status(uint64_t ctx, uint64_t *code) { *code = ff_outlink_get_status(vseq_ctx(ctx)->outputs[0]); return true; }
bool vseq_set_input_status(uint64_t ctx, uint64_t code) { ff_inlink_set_status(vseq_ctx(ctx)->inputs[0], code); return true; }

bool vseq_consume(uint64_t ctx, uint64_t window, uint64_t *result, uint64_t *frame)
{
    AVFrame *in = NULL;
    *result = ff_inlink_consume_samples(vseq_ctx(ctx)->inputs[0], window, window, &in);
    *frame = (uintptr_t)in;
    return true;
}

bool vseq_acknowledge(uint64_t ctx, uint64_t *known, uint64_t *code, uint64_t *stamp)
{
    int status = 0;
    int64_t pts = 0;
    *known = ff_inlink_acknowledge_status(vseq_ctx(ctx)->inputs[0], &status, &pts);
    *code = status;
    *stamp = pts;
    return true;
}

bool vseq_set_output_status(uint64_t ctx, uint64_t code, uint64_t stamp) { ff_outlink_set_status(vseq_ctx(ctx)->outputs[0], code, stamp); return true; }
bool vseq_wanted(uint64_t ctx, uint64_t *yes) { *yes = ff_outlink_frame_wanted(vseq_ctx(ctx)->outputs[0]); return true; }
bool vseq_request(uint64_t ctx) { ff_inlink_request_frame(vseq_ctx(ctx)->inputs[0]); return true; }

bool vseq_new(uint64_t ctx, uint64_t input, uint64_t *raw)
{
    AVFrame *out = ff_get_audio_buffer(vseq_ctx(ctx)->outputs[0], vseq_frame(input)->nb_samples);
    *raw = (uintptr_t)out;
    return out != NULL;
}

bool vseq_prepare(uint64_t ctx, uint64_t input, uint64_t channel)
{
    SuperEqualizerContext *s = vseq_state(ctx);
    AVFrame *in = vseq_frame(input);
    return vive_super_eq_input(in->extended_data[channel], (size_t)in->nb_samples * sizeof(float),
                               (uint8_t *)s->fsamples, (size_t)s->tabsize * sizeof(float));
}

bool vseq_transform(uint64_t ctx, uint64_t inverse)
{
    SuperEqualizerContext *s = vseq_state(ctx);
    if (inverse)
        s->itx_fn(s->irdft, s->fsamples, s->fsamples_out, sizeof(AVComplexFloat));
    else
        s->tx_fn(s->rdft, s->fsamples_out, s->fsamples, sizeof(float));
    return true;
}

bool vseq_mix(uint64_t ctx)
{
    SuperEqualizerContext *s = vseq_state(ctx);
    size_t bytes = (s->tabsize + 2) * sizeof(float);
    return vive_super_eq_mix((uint8_t *)s->fsamples_out, bytes, (const uint8_t *)s->ires, bytes, HAVE_BIGENDIAN);
}

bool vseq_combine(uint64_t ctx, uint64_t output, uint64_t channel)
{
    SuperEqualizerContext *s = vseq_state(ctx);
    AVFrame *out = vseq_frame(output);
    size_t bytes = (size_t)s->tabsize * sizeof(float);
    return vive_super_eq_overlap((const uint8_t *)s->fsamples, bytes, s->out->extended_data[channel], bytes,
                                 out->extended_data[channel], (size_t)out->nb_samples * sizeof(float),
                                 s->winlen, s->tabsize, HAVE_BIGENDIAN);
}

bool vseq_stamp(uint64_t input, uint64_t output) { vseq_frame(output)->pts = vseq_frame(input)->pts; return true; }
bool vseq_free(uint64_t raw) { AVFrame *frame = vseq_frame(raw); av_frame_free(&frame); return true; }
bool vseq_send(uint64_t ctx, uint64_t raw, uint64_t *status) { *status = ff_filter_frame(vseq_ctx(ctx)->outputs[0], vseq_frame(raw)); return true; }

static int activate(AVFilterContext *ctx)
{
    SuperEqualizerContext *s = ctx->priv;
    uint64_t status;
    return vive_super_eq_activate((uintptr_t)ctx, s->winlen, ctx->inputs[0]->ch_layout.nb_channels,
                                  AVERROR(ENOMEM), FFERROR_NOT_READY, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
