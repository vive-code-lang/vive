/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "sofalizer_setup.h"

typedef struct SofaRender {
    AVFilterContext *ctx;
    AVFrame *input, *output;
    int clips[2];
    int ear;
} SofaRender;

bool vso_planar_sample(uint64_t job, uint64_t channel, uint64_t sample, uint64_t *bits)
{
    SofaRender *r = (SofaRender *)(uintptr_t)job;
    const float *src = (const float *)r->input->extended_data[channel];
    *bits = av_float2int(src[sample]);
    return true;
}

bool vso_transform(uint8_t *input, size_t input_size, uint8_t *output, size_t output_size,
                   uint64_t job, uint64_t inverse)
{
    SofaRender *r = (SofaRender *)(uintptr_t)job;
    SOFAlizerContext *s = r->ctx->priv;
    unsigned ear = r->ear;
    if (inverse)
        s->itx_fn[ear](s->ifft[ear], output, input, sizeof(AVComplexFloat));
    else
        s->tx_fn[ear](s->fft[ear], output, input, sizeof(AVComplexFloat));
    return true;
}

static int time_ear(AVFilterContext *ctx, void *arg, int ear, int jobs)
{
    SofaRender *render = arg;
    SofaRender worker = *render;
    SOFAlizerContext *s = ctx->priv;
    bool planar = render->input->format == AV_SAMPLE_FMT_FLTP;
    size_t count = render->input->nb_samples, channels = s->n_conv, padded = s->sofa.n_samples;
    size_t capacity = s->buffer_length;
    uint64_t next, clips;
    worker.ear = ear;
    if (!vive_sofalizer_time(planar ? NULL : render->input->data[0], planar ? 0 : count * channels * sizeof(float),
                (const uint8_t *)s->data_ir[ear], channels * padded * sizeof(float),
                (const uint8_t *)s->delay[ear], channels * sizeof(int), render->output->extended_data[ear * planar],
                count * (planar ? 1 : 2) * sizeof(float), (uint8_t *)s->ringbuffer[ear],
                channels * capacity * sizeof(float), (uint8_t *)s->temp_src[ear], padded * sizeof(float),
                (uint8_t *)(s->temp_src[ear] + padded), vhp_time_extra(s->time_mode, padded) * sizeof(float),
                (uintptr_t)&worker, count, channels, ear, planar, s->sofa.ir_samples, padded, capacity,
                s->write[ear], s->lfe_channel, av_float2int(s->gain_lfe), HAVE_BIGENDIAN, s->time_mode,
                &next, &clips))
        return AVERROR_BUG;
    s->write[ear] = next;
    render->clips[ear] = clips;
    return 0;
}

static int frequency_ear(AVFilterContext *ctx, void *arg, int ear, int jobs)
{
    SofaRender *render = arg;
    SofaRender worker = *render;
    SOFAlizerContext *s = ctx->priv;
    bool planar = render->input->format == AV_SAMPLE_FMT_FLTP;
    size_t count = render->input->nb_samples, channels = s->n_conv, fft = s->n_fft * sizeof(AVComplexFloat);
    uint64_t next, clips;
    worker.ear = ear;
    if (!vive_sofalizer_frequency(planar ? NULL : render->input->data[0], planar ? 0 : count * channels * sizeof(float),
                (const uint8_t *)s->data_hrtf[ear], channels * fft, render->output->extended_data[ear * planar],
                count * (planar ? 1 : 2) * sizeof(float), (uint8_t *)s->ringbuffer[ear],
                s->buffer_length * sizeof(float), (uint8_t *)s->in_fft[ear], fft, (uint8_t *)s->out_fft[ear], fft,
                (uint8_t *)s->temp_afft[ear], fft, (uintptr_t)&worker, count, channels, ear, planar, s->sofa.ir_samples,
                s->write[ear], s->lfe_channel, av_float2int(s->gain_lfe), HAVE_BIGENDIAN, &next, &clips))
        return AVERROR_BUG;
    s->write[ear] = next;
    render->clips[ear] = clips;
    return 0;
}

static bool render_ears(uint64_t host, uint64_t input, uint64_t output, uint64_t *clippings,
                        avfilter_action_func *action)
{
    AVFilterContext *ctx = sofa_ctx(host);
    SofaRender args = { .ctx = ctx, .input = (AVFrame *)(uintptr_t)input, .output = (AVFrame *)(uintptr_t)output };
    int status[2] = {0};
    if (ff_filter_execute(ctx, action, &args, status, 2) < 0 || status[0] < 0 || status[1] < 0)
        return false;
    *clippings = args.clips[0] + args.clips[1];
    return true;
}

bool vso_time_jobs(uint64_t ctx, uint64_t input, uint64_t output, uint64_t *clips)
{
    return render_ears(ctx, input, output, clips, time_ear);
}

bool vso_frequency_jobs(uint64_t ctx, uint64_t input, uint64_t output, uint64_t *clips)
{
    return render_ears(ctx, input, output, clips, frequency_ear);
}

bool vso_clipping(uint64_t ctx, uint64_t input, uint64_t clips)
{
    AVFrame *in = (AVFrame *)(uintptr_t)input;
    av_log(sofa_ctx(ctx), AV_LOG_WARNING, "%d of %d samples clipped. Please reduce gain.\n", (int)clips, in->nb_samples * 2);
    return true;
}

bool vso_output_status(uint64_t ctx, uint64_t *status)
{
    *status = ff_outlink_get_status(sofa_ctx(ctx)->outputs[0]);
    return true;
}

bool vso_stop_input(uint64_t ctx, uint64_t status)
{
    ff_inlink_set_status(sofa_ctx(ctx)->inputs[0], (int)(int64_t)status);
    return true;
}

bool vso_consume(uint64_t ctx, uint64_t samples, uint64_t *raw, uint64_t *why)
{
    AVFilterLink *input = sofa_ctx(ctx)->inputs[0];
    AVFrame *frame = NULL;
    int ret = samples ? ff_inlink_consume_samples(input, samples, samples, &frame)
                      : ff_inlink_consume_frame(input, &frame);
    if (ret < 0) {
        *why = ret;
        return false;
    }
    *raw = (uintptr_t)frame;
    return true;
}

bool vso_input_status(uint64_t ctx, uint64_t *code, uint64_t *time)
{
    int status;
    int64_t pts;
    if (!ff_inlink_acknowledge_status(sofa_ctx(ctx)->inputs[0], &status, &pts))
        return false;
    *code = status;
    *time = pts;
    return true;
}

bool vso_close_output(uint64_t ctx, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(sofa_ctx(ctx)->outputs[0], (int)(int64_t)code, (int64_t)pts);
    return true;
}

bool vso_wanted(uint64_t ctx, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(sofa_ctx(ctx)->outputs[0]);
    return true;
}

bool vso_request(uint64_t ctx)
{
    ff_inlink_request_frame(sofa_ctx(ctx)->inputs[0]);
    return true;
}

bool vso_allocate(uint64_t ctx, uint64_t input, uint64_t *raw)
{
    AVFrame *in = (AVFrame *)(uintptr_t)input;
    AVFrame *out = ff_get_audio_buffer(sofa_ctx(ctx)->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *raw = (uintptr_t)out;
    return true;
}

bool vso_release(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool vso_forward(uint64_t ctx, uint64_t frame, uint64_t *status)
{
    *status = ff_filter_frame(sofa_ctx(ctx)->outputs[0], (AVFrame *)(uintptr_t)frame);
    return true;
}

static int activate(AVFilterContext *ctx)
{
    SOFAlizerContext *s = ctx->priv;
    uint64_t code;
    return vive_sofalizer_activate((uintptr_t)ctx, s->nb_samples, s->type == FREQUENCY_DOMAIN,
                    AVERROR(ENOMEM), FFERROR_NOT_READY, &code) ? (int)(int64_t)code : AVERROR_BUG;
}
