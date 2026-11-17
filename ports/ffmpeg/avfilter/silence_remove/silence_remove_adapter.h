/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "remove.h"
#include "libavutil/intfloat.h"
#include "libavutil/intreadwrite.h"

static AVFilterContext *sr_ctx(uint64_t ctx) { return (AVFilterContext *)(uintptr_t)ctx; }
static AVFrame *sr_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

static av_cold int init(AVFilterContext *ctx)
{
    SilenceRemoveContext *s = ctx->priv;
    uint64_t periods, restart;
    if (!vive_remove_init((int64_t)s->stop_periods, &periods, &restart))
        return AVERROR_BUG;
    s->stop_periods = (int)periods;
    s->restart = (int)restart;
    return 0;
}

static int config_input(AVFilterLink *link)
{
    SilenceRemoveContext *s = link->dst->priv;
    uint64_t window, first, a, last, b;
    if (!vive_remove_config(s->phase[0].history, sizeof(s->phase[0].history),
                            s->phase[1].history, sizeof(s->phase[1].history),
                            link->sample_rate, s->window_duration_opt, s->start_duration_opt,
                            s->start_silence_opt, s->stop_duration_opt, s->stop_silence_opt,
                            &window, &first, &a, &last, &b))
        return AVERROR_BUG;
    s->window_duration = window;
    s->start_duration = first;
    s->start_silence = a;
    s->stop_duration = last;
    s->stop_silence = b;
    s->next_pts = AV_NOPTS_VALUE;
    return 0;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    SilenceRemoveContext *s = ctx->priv;
    for (size_t i = 0; i < FF_ARRAY_ELEMS(s->phase); i++)
        for (size_t j = 0; j < FF_ARRAY_ELEMS(s->phase[i].buffers); j++)
            av_freep(&s->phase[i].buffers[j]);
}

static int config_output(AVFilterLink *out)
{
    SilenceRemoveContext *s = out->src->priv;
    int width = av_get_bytes_per_sample(out->format);
    uninit(out->src);
    for (size_t i = 0; i < FF_ARRAY_ELEMS(s->phase); i++) {
        RemovePhase *p = s->phase + i;
        uint64_t keep = i ? s->stop_silence : s->start_silence;
        if (!vive_remove_storage(p->history, sizeof(p->history), out->ch_layout.nb_channels,
                                 width, s->window_duration, keep,
                                 s->detection, p->sizes, p->sizes + 1, p->sizes + 2, p->sizes + 3))
            return AVERROR_BUG;
        for (size_t j = 0; j < FF_ARRAY_ELEMS(p->buffers); j++) {
            if (p->sizes[j] > SIZE_MAX)
                return AVERROR(ENOMEM);
            p->buffers[j] = av_mallocz(p->sizes[j]);
            if (!p->buffers[j])
                return AVERROR(ENOMEM);
        }
    }
    return 0;
}

bool ff_vive_silence_remove_run_stage(uint64_t ctx, uint64_t input, uint64_t output, uint64_t stop,
                   uint64_t shared, uint64_t samples, uint64_t *produced)
{
    AVFilterContext *avctx = sr_ctx(ctx);
    SilenceRemoveContext *s = avctx->priv;
    RemovePhase *p = s->phase + stop;
    AVFrame *in = sr_frame(input), *out = sr_frame(output);
    size_t width = av_get_bytes_per_sample(out->format);
    size_t channels = out->ch_layout.nb_channels;
    return vive_remove_stage(shared ? NULL : in->data[0], shared ? 0 : in->nb_samples * channels * width,
                             out->data[0], out->nb_samples * channels * width, p->history, sizeof(p->history),
                             p->buffers[0], p->sizes[0], p->buffers[1], p->sizes[1],
                             p->buffers[2], p->sizes[2], p->buffers[3], p->sizes[3],
                             samples, channels, width, HAVE_BIGENDIAN, stop, s->restart,
                             stop ? s->stop_periods : s->start_periods,
                             stop ? s->stop_duration : s->start_duration,
                             stop ? s->stop_silence : s->start_silence,
                             stop ? s->stop_mode : s->start_mode, s->detection,
                             av_double2int(stop ? s->stop_threshold : s->start_threshold),
                             avctx->is_disabled, produced);
}

bool ff_vive_silence_remove_output_status(uint64_t ctx, uint64_t *code)
{
    *code = ff_outlink_get_status(sr_ctx(ctx)->outputs[0]);
    return true;
}
bool ff_vive_silence_remove_end_input(uint64_t ctx, uint64_t code)
{
    ff_inlink_set_status(sr_ctx(ctx)->inputs[0], (int)(int64_t)code);
    return true;
}
bool ff_vive_silence_remove_consume(uint64_t ctx, uint64_t *raw, uint64_t *why)
{
    AVFrame *in = NULL;
    int ret = ff_inlink_consume_frame(sr_ctx(ctx)->inputs[0], &in);
    if (ret < 0) {
        *why = (int64_t)ret;
        return false;
    }
    *raw = (uintptr_t)in;
    return true;
}
bool ff_vive_silence_remove_clock(uint64_t ctx, uint64_t raw, uint64_t *pts, uint64_t *samples, uint64_t *next)
{
    SilenceRemoveContext *s = sr_ctx(ctx)->priv;
    *pts = sr_frame(raw)->pts;
    *samples = sr_frame(raw)->nb_samples;
    *next = s->next_pts;
    return true;
}
bool ff_vive_silence_remove_options(uint64_t ctx, uint64_t *start, uint64_t *stop, uint64_t *started,
                 uint64_t *copy, uint64_t *first, uint64_t *last)
{
    SilenceRemoveContext *s = sr_ctx(ctx)->priv;
    *start = s->start_periods;
    *stop = s->stop_periods;
    *started = AV_RL64(s->phase[0].history + 24) == UINT64_MAX;
    *copy = s->timestamp_mode;
    *first = s->start_silence;
    *last = s->stop_silence;
    return true;
}
bool ff_vive_silence_remove_remember(uint64_t ctx, uint64_t next)
{
    ((SilenceRemoveContext *)sr_ctx(ctx)->priv)->next_pts = (int64_t)next;
    return true;
}
bool ff_vive_silence_remove_timestamp(uint64_t raw, uint64_t pts) { sr_frame(raw)->pts = (int64_t)pts; return true; }
bool ff_vive_silence_remove_set_samples(uint64_t raw, uint64_t count) { sr_frame(raw)->nb_samples = count; return true; }
bool ff_vive_silence_remove_new_output(uint64_t ctx, uint64_t size, uint64_t *raw, uint64_t *why)
{
    *raw = (uintptr_t)ff_get_audio_buffer(sr_ctx(ctx)->outputs[0], size);
    if (!*raw) {
        *why = (int64_t)AVERROR(ENOMEM);
        return false;
    }
    return true;
}
bool ff_vive_silence_remove_free(uint64_t raw) { AVFrame *f = sr_frame(raw); av_frame_free(&f); return true; }
bool ff_vive_silence_remove_send(uint64_t ctx, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(sr_ctx(ctx)->outputs[0], sr_frame(raw));
    return true;
}
bool ff_vive_silence_remove_ready(uint64_t ctx) { ff_filter_set_ready(sr_ctx(ctx), 100); return true; }
bool ff_vive_silence_remove_ack(uint64_t ctx, uint64_t *code, uint64_t *pts)
{
    int status;
    int64_t stamp;
    if (!ff_inlink_acknowledge_status(sr_ctx(ctx)->inputs[0], &status, &stamp))
        return false;
    *code = status;
    *pts = stamp;
    return true;
}
bool ff_vive_silence_remove_end_output(uint64_t ctx, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(sr_ctx(ctx)->outputs[0], (int)(int64_t)code, (int64_t)pts);
    return true;
}
bool ff_vive_silence_remove_wanted(uint64_t ctx) { return ff_outlink_frame_wanted(sr_ctx(ctx)->outputs[0]); }
bool ff_vive_silence_remove_request(uint64_t ctx) { ff_inlink_request_frame(sr_ctx(ctx)->inputs[0]); return true; }

static int activate(AVFilterContext *ctx)
{
    uint64_t status;
    if (!vive_remove_activate((uintptr_t)ctx, FFERROR_NOT_READY, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
