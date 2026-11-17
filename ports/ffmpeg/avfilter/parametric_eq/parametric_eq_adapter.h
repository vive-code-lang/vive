/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "libavutil/intfloat.h"
#include "parametric_eq.h"

typedef struct EqParams {
    AVFilterLink *link;
    const char *text;
} EqParams;

typedef struct EqJob {
    AVFilterContext *ctx;
    AVFrame *frame;
    atomic_bool failed;
} EqJob;

bool vpeq_number(uint64_t raw, uint64_t at, uint64_t integer, uint64_t *value, uint64_t *consumed)
{
    EqParams *p = (EqParams *)(uintptr_t)raw;
    int end = 0;
    if (integer) {
        int result = 0;
        sscanf(p->text + at, "%d%n", &result, &end);
        *value = (int64_t)result;
    } else {
        double result = 0.;
        sscanf(p->text + at, "%lf%n", &result, &end);
        *value = av_double2int(result);
    }
    *consumed = end;
    return true;
}

bool vpeq_install(uint64_t raw, uint64_t channel, uint64_t freq, uint64_t width, uint64_t gain,
                  uint64_t kind, uint64_t *status)
{
    EqParams *p = (EqParams *)(uintptr_t)raw;
    AudioNEqualizerContext *s = p->link->dst->priv;
    const size_t size = sizeof(*s->filters);
    uint8_t *band = av_dynarray2_add((void **)&s->filters, &s->nb_filters, size, NULL);
    if (!band) {
        *status = AVERROR(ENOMEM);
        return true;
    }
    memset(band, 0, size);
    *status = 0;
    return vive_eq_edit(band, size, 1, channel, kind, freq, width, gain,
                        p->link->ch_layout.nb_channels, p->link->sample_rate, HAVE_BIGENDIAN);
}

bool vpeq_change(uint64_t raw, uint64_t index, uint64_t freq, uint64_t width, uint64_t gain)
{
    EqParams *p = (EqParams *)(uintptr_t)raw;
    AudioNEqualizerContext *s = p->link->dst->priv;
    EqualizatorFilter *band = &s->filters[index];
    return vive_eq_edit(band->bytes, sizeof(*band), 0, 0, 0, freq, width, gain,
                        p->link->ch_layout.nb_channels, p->link->sample_rate, HAVE_BIGENDIAN);
}

static int config_input(AVFilterLink *link)
{
    AudioNEqualizerContext *s = link->dst->priv;
    EqParams params = { link, s->args };
    uint64_t status;
    av_freep(&s->filters);
    s->nb_filters = 0;
    if (!s->args)
        return AVERROR(ENOMEM);
    return vive_eq_configure((const uint8_t *)s->args, strlen(s->args), (uintptr_t)&params,
                             AVERROR(EINVAL), &status) ? (int)(int64_t)status : AVERROR_BUG;
}

bool vpeq_color(const uint8_t *name, size_t length, uint64_t raw, uint64_t *pixel)
{
    uint8_t rgba[4] = { 255, 255, 255, 255 };
    av_parse_color(rgba, (const char *)name, length, (AVFilterContext *)(uintptr_t)raw);
    *pixel = AV_RL32(rgba);
    return true;
}

static bool equalizer_curve(AVFilterContext *ctx, AVFilterLink *link, AVFrame *out)
{
    AudioNEqualizerContext *s = ctx->priv;
    if (!s->colors)
        return true;
    return vive_eq_curve((const uint8_t *)s->filters, (size_t)s->nb_filters * sizeof(*s->filters),
                         (const uint8_t *)s->colors, strlen(s->colors), out->data[0],
                         (size_t)s->h * out->linesize[0], (uintptr_t)ctx, link->ch_layout.nb_channels,
                         s->w, s->h, out->linesize[0], s->fscale, av_double2int(s->mag), HAVE_BIGENDIAN);
}

bool vpeq_redraw(uint64_t raw, uint64_t *status)
{
    EqParams *p = (EqParams *)(uintptr_t)raw;
    AudioNEqualizerContext *s = p->link->dst->priv;
    int ret = av_frame_make_writable(s->video);
    *status = ret;
    return ret < 0 || equalizer_curve(p->link->dst, p->link, s->video);
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int res_len, int flags)
{
    AudioNEqualizerContext *s = ctx->priv;
    EqParams params = { ctx->inputs[0], args };
    uint64_t status;
    return vive_eq_command((const uint8_t *)cmd, strlen(cmd), (const uint8_t *)args, strlen(args),
                           (uintptr_t)&params, s->nb_filters, params.link->sample_rate, s->draw_curves,
                           AVERROR(EINVAL), AVERROR(ENOSYS), &status) ? (int)(int64_t)status : AVERROR_BUG;
}

bool vpeq_band(uint64_t raw, uint64_t index, uint64_t channel)
{
    EqJob *job = (EqJob *)(uintptr_t)raw;
    AudioNEqualizerContext *s = job->ctx->priv;
    return vive_eq_band_samples(s->filters[index].bytes + 48, 288, job->frame->extended_data[channel],
                                (size_t)job->frame->nb_samples * sizeof(double), HAVE_BIGENDIAN);
}

static int filter_channels(AVFilterContext *ctx, void *opaque, int slice, int count)
{
    EqJob *job = opaque;
    AudioNEqualizerContext *s = ctx->priv;
    if (!vive_eq_slice((const uint8_t *)s->filters, (size_t)s->nb_filters * sizeof(*s->filters),
                       (uintptr_t)job, job->frame->ch_layout.nb_channels, slice, count, HAVE_BIGENDIAN))
        atomic_store(&job->failed, true);
    return 0;
}

bool vpeq_schedule(uint64_t raw, uint64_t frame)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AVFilterContext *ctx = link->dst;
    EqJob job = { .ctx = ctx, .frame = (AVFrame *)(uintptr_t)frame };
    atomic_init(&job.failed, false);
    ff_filter_execute(ctx, filter_channels, &job, NULL,
                      FFMIN(link->ch_layout.nb_channels, ff_filter_get_nb_threads(ctx)));
    return !atomic_load(&job.failed);
}

bool vpeq_audio(uint64_t raw, uint64_t input, uint64_t *status)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    *status = ff_filter_frame(link->dst->outputs[0], (AVFrame *)(uintptr_t)input);
    return true;
}

bool vpeq_image(uint64_t raw, uint64_t input, uint64_t *status)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AVFilterContext *ctx = link->dst;
    AudioNEqualizerContext *s = ctx->priv;
    AVFrame *buf = (AVFrame *)(uintptr_t)input, *clone;
    s->video->pts = buf->pts + av_rescale_q(buf->nb_samples, (AVRational){ 1, link->sample_rate },
                                            ctx->outputs[0]->time_base);
    clone = av_frame_clone(s->video);
    *status = clone ? ff_filter_frame(ctx->outputs[1], clone) : AVERROR(ENOMEM);
    return true;
}

bool vpeq_discard(uint64_t raw)
{
    AVFrame *input = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&input);
    return true;
}

static int filter_frame(AVFilterLink *link, AVFrame *frame)
{
    AudioNEqualizerContext *s = link->dst->priv;
    uint64_t status;
    return vive_eq_frame((uintptr_t)link, (uintptr_t)frame, link->dst->is_disabled, s->draw_curves,
                         AVERROR_BUG, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
