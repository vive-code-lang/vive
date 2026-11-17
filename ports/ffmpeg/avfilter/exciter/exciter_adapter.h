/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "exciter.h"
#include "libavutil/intfloat.h"

static AVFilterContext *vex_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AVFilterLink *vex_link(uint64_t raw) { return (AVFilterLink *)(uintptr_t)raw; }
static AVFrame *vex_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vex_state(uint64_t raw, uint64_t channels, uint64_t lane_bytes)
{
    AExciterContext *s = vex_ctx(raw)->priv;
    size_t bytes = channels * lane_bytes;
    uint8_t *history = av_realloc_array(s->history, channels, lane_bytes);
    if (!history)
        return false;
    memset(history + s->history_bytes, 0, bytes - s->history_bytes);
    s->history = history;
    s->history_bytes = bytes;
    return true;
}

bool vex_coefficients(uint64_t raw)
{
    AVFilterContext *ctx = vex_ctx(raw);
    AExciterContext *s = ctx->priv;
    return vive_exciter_coefficients(s->coefficients, sizeof(s->coefficients), ctx->inputs[0]->sample_rate,
                                     av_double2int(s->blend), av_double2int(s->drive),
                                     av_double2int(s->freq), av_double2int(s->ceil));
}

bool vex_option(uint64_t raw, uint64_t cmd, uint64_t arg, uint64_t res, uint64_t size, uint64_t flags,
                uint64_t *status)
{
    *status = ff_filter_process_command(vex_ctx(raw), (const char *)(uintptr_t)cmd,
                                        (const char *)(uintptr_t)arg, (char *)(uintptr_t)res, size, flags);
    return true;
}

bool vex_output(uint64_t raw, uint64_t input, uint64_t *result)
{
    AVFrame *in = vex_frame(input), *out = ff_get_audio_buffer(vex_link(raw), in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *result = (uintptr_t)out;
    return true;
}

bool vex_render(uint64_t raw, uint64_t input, uint64_t output)
{
    AVFilterLink *link = vex_link(raw);
    AVFrame *in = vex_frame(input), *out = vex_frame(output);
    AExciterContext *s = link->dst->priv;
    int channels = link->ch_layout.nb_channels;
    size_t bytes = (size_t)in->nb_samples * channels * sizeof(double);
    const uint8_t *source = in == out ? NULL : in->data[0];
    return vive_exciter_samples(source, source ? bytes : 0, s->coefficients, sizeof(s->coefficients),
                                out->data[0], bytes, s->history, s->history_bytes, channels,
                                av_double2int(s->level_in), av_double2int(s->level_out), av_double2int(s->amount),
                                s->listen, av_double2int(s->ceil), link->dst->is_disabled, HAVE_BIGENDIAN);
}

bool vex_free(uint64_t raw)
{
    AVFrame *frame = vex_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vex_send(uint64_t link, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(vex_link(link)->dst->outputs[0], vex_frame(raw));
    return true;
}

static int config_input(AVFilterLink *link)
{
    AExciterContext *s = link->dst->priv;
    uint64_t status;
    return vive_exciter_setup((uintptr_t)link->dst, link->ch_layout.nb_channels,
                              s->history_bytes, AVERROR(ENOMEM), &status) ? (int)(int64_t)status : AVERROR_BUG;
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    uint64_t status;
    return vive_exciter_frame((uintptr_t)link, (uintptr_t)in, av_frame_is_writable(in), AVERROR(ENOMEM), &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *arg,
                           char *res, int size, int flags)
{
    AExciterContext *s = ctx->priv;
    AVFilterLink *input = ctx->inputs[0];
    uint64_t status;
    return vive_exciter_command((uintptr_t)ctx, (uintptr_t)cmd, (uintptr_t)arg,
                                (uintptr_t)res, size, flags, input ? input->ch_layout.nb_channels : 0,
                                s->history_bytes, AVERROR(ENOMEM), &status) ? (int)(int64_t)status : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    AExciterContext *s = ctx->priv;
    av_freep(&s->history);
}
