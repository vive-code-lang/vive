/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "audio_mix.h"
#include "audio_planes.h"
#include "float_dsp_features.h"

typedef struct MultiplyFrame {
    AVFilterContext *ctx;
    AudioMultiplyContext *s;
    AVFrame *out;
    _Alignas(16) uint8_t lane[128];
} MultiplyFrame;

static MultiplyFrame *vml_run(uint64_t raw)
{
    return (MultiplyFrame *)(uintptr_t)raw;
}

bool vml_output_status(uint64_t raw, uint64_t *status)
{
    *status = ff_outlink_get_status(vml_run(raw)->ctx->outputs[0]);
    return true;
}

bool vml_stop(uint64_t raw, uint64_t i, uint64_t code)
{
    ff_inlink_set_status(vml_run(raw)->ctx->inputs[i], (int)(int64_t)code);
    return true;
}

bool vml_state(uint64_t raw, uint64_t i, uint64_t *queued, uint64_t *held)
{
    MultiplyFrame *run = vml_run(raw);
    *queued = ff_inlink_queued_samples(run->ctx->inputs[i]);
    *held = run->s->frames[i] != NULL;
    return true;
}

bool vml_available(uint64_t raw, uint64_t i, uint64_t count, uint64_t *available)
{
    *available = ff_inlink_check_available_samples(vml_run(raw)->ctx->inputs[i], count) > 0;
    return true;
}

bool vml_consume(uint64_t raw, uint64_t i, uint64_t count, uint64_t *status)
{
    MultiplyFrame *run = vml_run(raw);
    *status = ff_inlink_consume_samples(run->ctx->inputs[i], count, count, &run->s->frames[i]);
    return true;
}

bool vml_shape(uint64_t raw, uint64_t *samples, uint64_t *planes)
{
    MultiplyFrame *run = vml_run(raw);
    *samples = run->s->frames[0]->nb_samples;
    *planes = run->s->planes;
    return true;
}

bool vml_new(uint64_t raw, uint64_t count)
{
    MultiplyFrame *run = vml_run(raw);
    AVFrame *a = run->s->frames[0];
    run->out = ff_get_audio_buffer(run->ctx->outputs[0], count);
    if (!run->out)
        return false;
    run->out->pts = a->pts;
    run->out->duration = a->duration;
    return true;
}

bool vml_channel(uint64_t raw, uint64_t i)
{
    MultiplyFrame *run = vml_run(raw);
    AVFrame *a = run->s->frames[0], *b = run->s->frames[1], *out = run->out;
    AVFrame *frames[] = {a, b, out};
    size_t bytes = mix_plane_bytes(frames, FF_ARRAY_ELEMS(frames), i,
                                   (size_t)a->nb_samples * run->s->stride, run->s->width);
    return vive_amultiply_row(a->extended_data[i], bytes, b->extended_data[i], bytes,
                              out->extended_data[i], bytes, run->lane, sizeof(run->lane),
                              run->s->width == 8, run->s->product_profile, HAVE_BIGENDIAN);
}

bool vml_release(uint64_t raw, uint64_t i)
{
    av_frame_free(&vml_run(raw)->s->frames[i]);
    return true;
}

bool vml_discard(uint64_t raw)
{
    av_frame_free(&vml_run(raw)->out);
    return true;
}

bool vml_deliver(uint64_t raw, uint64_t *status)
{
    MultiplyFrame *run = vml_run(raw);
    *status = ff_filter_frame(run->ctx->outputs[0], run->out);
    return true;
}

bool vml_ack(uint64_t raw, uint64_t i, uint64_t *status, uint64_t *stamp)
{
    int code;
    int64_t pts;
    if (!ff_inlink_acknowledge_status(vml_run(raw)->ctx->inputs[i], &code, &pts))
        return false;
    *status = code;
    *stamp = pts;
    return true;
}

bool vml_publish(uint64_t raw, uint64_t status, uint64_t stamp)
{
    ff_outlink_set_status(vml_run(raw)->ctx->outputs[0], (int)(int64_t)status, (int64_t)stamp);
    return true;
}

bool vml_wanted(uint64_t raw, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(vml_run(raw)->ctx->outputs[0]);
    return true;
}

bool vml_request(uint64_t raw, uint64_t index)
{
    ff_inlink_request_frame(vml_run(raw)->ctx->inputs[index]);
    return true;
}

static int activate(AVFilterContext *ctx)
{
    MultiplyFrame run = { .ctx = ctx, .s = ctx->priv };
    uint64_t status;
    return vive_amultiply_activate((uintptr_t)&run, AVERROR(ENOMEM), &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}

static int config_output(AVFilterLink *out)
{
    AVFilterLink *in = out->src->inputs[0];
    AudioMultiplyContext *s = out->src->priv;
    int planar = av_sample_fmt_is_planar(in->format);
    s->planes = planar ? in->ch_layout.nb_channels : 1;
    s->width = av_get_bytes_per_sample(in->format);
    s->stride = s->width * (planar ? 1 : in->ch_layout.nb_channels);
    return vive_amultiply_profile(FF_VIVE_FLOAT_NATIVE, ff_vive_float_dsp_features(av_get_cpu_flags()),
                                  s->width, &s->product_profile) ? 0 : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    AudioMultiplyContext *s = ctx->priv;
    av_frame_free(&s->frames[0]);
    av_frame_free(&s->frames[1]);
}
