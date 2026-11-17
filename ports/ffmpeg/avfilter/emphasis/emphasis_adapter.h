/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "emphasis.h"
#include "libavutil/intfloat.h"

typedef struct EmphasisSlice {
    AVFilterContext *ctx;
    AVFrame *in;
    AVFrame *out;
} EmphasisSlice;

typedef struct EmphasisCommand {
    AVFilterContext *ctx;
    const char *name;
    const char *args;
    char *result;
    int length;
    int flags;
} EmphasisCommand;

static AVFilterLink *em_link(uint64_t link) { return (AVFilterLink *)(uintptr_t)link; }
static AVFrame *em_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vem_reserve(uint64_t raw)
{
    AVFilterLink *link = em_link(raw);
    AudioEmphasisContext *s = link->dst->priv;
    s->w = ff_get_audio_buffer(link, 4);
    return s->w != NULL;
}

bool vem_coefficients(uint64_t raw)
{
    AVFilterLink *link = em_link(raw);
    AudioEmphasisContext *s = link->dst->priv;
    uint64_t use_lowpass;
    if (!vive_emphasis_design((uint8_t *)s->coefficients, sizeof(s->coefficients),
                              link->sample_rate, s->type, s->mode, HAVE_BIGENDIAN, &use_lowpass))
        return false;
    s->brickwall = use_lowpass;
    return true;
}

static int config_input(AVFilterLink *link)
{
    AudioEmphasisContext *s = link->dst->priv;
    uint64_t status;
    return vive_emphasis_config((uintptr_t)link, s->w != NULL, AVERROR(ENOMEM), &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}

bool vem_apply(uint64_t raw, uint64_t *status)
{
    EmphasisCommand *c = (EmphasisCommand *)(uintptr_t)raw;
    *status = ff_filter_process_command(c->ctx, c->name, c->args, c->result, c->length, c->flags);
    return true;
}

bool vem_configure(uint64_t raw, uint64_t *status)
{
    EmphasisCommand *c = (EmphasisCommand *)(uintptr_t)raw;
    *status = config_input(c->ctx->inputs[0]);
    return true;
}

static int process_command(AVFilterContext *ctx, const char *name, const char *args,
                           char *result, int length, int flags)
{
    EmphasisCommand command = {ctx, name, args, result, length, flags};
    uint64_t status;
    return vive_emphasis_command((uintptr_t)&command, &status) ? (int)(int64_t)status : AVERROR_BUG;
}

bool vem_plane(uint64_t raw, uint64_t channel)
{
    EmphasisSlice *slices = (EmphasisSlice *)(uintptr_t)raw;
    AudioEmphasisContext *s = slices->ctx->priv;
    size_t bytes = slices->in->nb_samples * sizeof(double);
    bool separate = slices->in != slices->out;
    return vive_emphasis_plane(separate ? slices->in->extended_data[channel] : NULL, separate ? bytes : 0,
                               (const uint8_t *)s->coefficients, sizeof(s->coefficients),
                               slices->out->extended_data[channel], bytes, s->w->extended_data[channel],
                               4 * sizeof(double), s->brickwall, av_double2int(s->level_in),
                               av_double2int(s->level_out), HAVE_BIGENDIAN);
}

static int channel_slice(AVFilterContext *ctx, void *raw, int index, int jobs)
{
    EmphasisSlice *slices = raw;
    return vive_emphasis_slice((uintptr_t)slices, slices->in->ch_layout.nb_channels, index, jobs) ? 0 : AVERROR_BUG;
}

bool vem_render(uint64_t raw, uint64_t input, uint64_t output)
{
    AVFilterContext *ctx = em_link(raw)->dst;
    EmphasisSlice slices = {ctx, em_frame(input), em_frame(output)};
    int jobs = FFMIN(slices.in->ch_layout.nb_channels, ff_filter_get_nb_threads(ctx));
    return ff_filter_execute(ctx, channel_slice, &slices, NULL, jobs) >= 0;
}

bool vem_output(uint64_t raw, uint64_t input, uint64_t *output)
{
    AVFrame *in = em_frame(input);
    AVFrame *out = ff_get_audio_buffer(em_link(raw)->dst->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *output = (uintptr_t)out;
    return true;
}

bool vem_free(uint64_t raw)
{
    AVFrame *frame = em_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vem_send(uint64_t raw, uint64_t frame, uint64_t *status)
{
    *status = ff_filter_frame(em_link(raw)->dst->outputs[0], em_frame(frame));
    return true;
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    uint64_t status;
    return vive_emphasis_frame((uintptr_t)link, (uintptr_t)in, av_frame_is_writable(in),
                               AVERROR(ENOMEM), &status) ? (int)(int64_t)status : AVERROR_BUG;
}
