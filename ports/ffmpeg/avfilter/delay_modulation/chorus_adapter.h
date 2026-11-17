/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Copyright (c) 1998 Juergen Mueller And Sundry Contributors
 * This source code is freely redistributable and may be used for
 * any purpose. This copyright notice must be maintained.
 * Juergen Mueller And Sundry Contributors are not responsible for
 * the consequences of using this software.
 * Copyright (c) 2015 Paul B Mahol
 */
#include <delay_modulation.h>
#include "libavutil/intfloat.h"

typedef struct ViveChorusTap {
    uint64_t start;
    int32_t depth;
    uint32_t decay;
} ViveChorusTap;

typedef struct ChorusOption {
    const char *text;
    float **values;
} ChorusOption;

static ChorusOption chorus_option(ChorusContext *s, unsigned field)
{
    const ChorusOption options[] = {
        { s->delays_str, &s->delays }, { s->decays_str, &s->decays },
        { s->speeds_str, &s->speeds }, { s->depths_str, &s->depths },
    };
    return options[field];
}

bool vde_chorus_reserve(uint64_t host, uint64_t field)
{
    ChorusContext *s = (ChorusContext *)(uintptr_t)host;
    ChorusOption opt = chorus_option(s, field);
    uint64_t capacity;
    if (!vive_chorus_space((const uint8_t *)opt.text, strlen(opt.text), &capacity))
        return false;
    *opt.values = av_realloc_f(*opt.values, capacity, sizeof(float));
    s->capacity[field] = capacity;
    return *opt.values != NULL;
}

bool vde_chorus_scan(uint64_t text, uint64_t at, uint64_t *bits)
{
    float value;
    if (sscanf((const char *)(uintptr_t)text + at, "%f", &value) != 1)
        return false;
    *bits = av_float2int(value);
    return true;
}

bool vde_chorus_decode(uint64_t host, uint64_t field, uint64_t *count)
{
    ChorusContext *s = (ChorusContext *)(uintptr_t)host;
    ChorusOption opt = chorus_option(s, field);
    return vive_chorus_parse((const uint8_t *)opt.text, strlen(opt.text), (uint8_t *)*opt.values,
                             s->capacity[field] * sizeof(float), (uintptr_t)opt.text, HAVE_BIGENDIAN, count);
}

bool vde_chorus_taps(uint64_t host, uint64_t count)
{
    ChorusContext *s = (ChorusContext *)(uintptr_t)host;
    s->num_chorus = count;
    s->next_pts = AV_NOPTS_VALUE;
    s->taps = av_calloc(count + 1, sizeof(*s->taps));
    return s->taps != NULL;
}

static int init(AVFilterContext *ctx)
{
    ChorusContext *s = ctx->priv;
    static const char *const errors[] = {
        NULL, "Both delays & decays & speeds & depths must be set.\n",
        "Number of delays & decays & speeds & depths given must be same.\n",
        "At least one delay & decay & speed & depth must be set.\n",
    };
    uint64_t reason;
    unsigned provided = !!s->delays_str | (!!s->decays_str << 1) |
                        (!!s->speeds_str << 2) | (!!s->depths_str << 3);
    if (!vive_chorus_counts((uintptr_t)s, provided, &reason))
        return AVERROR_BUG;
    if (!reason)
        return 0;
    if (reason == 4)
        return AVERROR(ENOMEM);
    av_log(ctx, AV_LOG_ERROR, "%s", errors[reason]);
    return AVERROR(EINVAL);
}

static ChorusContext *chorus_ctx(uint64_t output)
{
    return ((AVFilterLink *)(uintptr_t)output)->src->priv;
}

bool vde_chorus_waves(uint64_t output, uint64_t entries)
{
    ChorusContext *s = chorus_ctx(output);
    s->waves = av_malloc_array(entries, sizeof(*s->waves));
    return s->waves != NULL;
}

bool vde_chorus_wave(uint64_t output, uint64_t index, uint64_t upper)
{
    ChorusContext *s = chorus_ctx(output);
    const ViveChorusTap *tap = &s->taps[index];
    ff_generate_wave_table(WAVE_SIN, AV_SAMPLE_FMT_S32, s->waves + tap->start,
                           tap[1].start - tap->start, 0., av_int2double(upper), 0);
    return true;
}

bool vde_chorus_warn(uint64_t output)
{
    AVFilterLink *out = (AVFilterLink *)(uintptr_t)output;
    av_log(out->src, AV_LOG_WARNING, "output gain can cause saturation or clipping of output\n");
    return true;
}

bool vde_chorus_ring(uint64_t output, uint64_t channels, uint64_t count, uint64_t frames, uint64_t *status)
{
    AVFilterLink *out = (AVFilterLink *)(uintptr_t)output;
    ChorusContext *s = out->src->priv;
    s->channels = channels;
    s->max_samples = s->fade_out = frames;
    s->counter = av_calloc(channels, sizeof(*s->counter));
    s->phases = av_calloc(channels, count * sizeof(*s->phases));
    if (!s->counter || !s->phases)
        *status = AVERROR(ENOMEM);
    else
        *status = av_samples_alloc_array_and_samples(&s->chorusbuf, NULL, channels, frames, out->format, 0);
    return true;
}

static int config_output(AVFilterLink *out)
{
    ChorusContext *s = out->src->priv;
    size_t bytes = (size_t)s->num_chorus * sizeof(float);
    uint64_t status;
    if (!vive_chorus_setup((uint8_t *)s->delays, bytes, (uint8_t *)s->decays, bytes,
                           (uint8_t *)s->speeds, bytes, (uint8_t *)s->depths, bytes,
                           (uint8_t *)s->taps, ((size_t)s->num_chorus + 1) * sizeof(*s->taps),
                           (uintptr_t)out, out->ch_layout.nb_channels, s->num_chorus, out->sample_rate,
                           av_float2int(s->in_gain), av_float2int(s->out_gain), HAVE_BIGENDIAN,
                           AVERROR(ENOMEM), AVERROR(EINVAL), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static bool chorus_plane(AVFilterLink *link, AVFrame *in, AVFrame *out, unsigned ch,
                         uint64_t phase, uint64_t cursor, uint64_t *next_phase, uint64_t *next_cursor)
{
    ChorusContext *s = link->dst->priv;
    size_t n = s->num_chorus, bytes = (size_t)in->nb_samples * sizeof(float);
    const uint8_t *src = in == out ? NULL : in->extended_data[ch];
    uint64_t next;
    if (!vive_chorus_row(src, src ? bytes : 0, out->extended_data[ch], bytes,
                         s->chorusbuf[ch], (size_t)s->max_samples * sizeof(float),
                         (uint8_t *)(s->phases + ch * n), n * sizeof(*s->phases),
                         (uint8_t *)s->taps, (n + 1) * sizeof(*s->taps),
                         (uint8_t *)s->waves, s->taps[n].start * sizeof(*s->waves),
                         av_float2int(s->in_gain), av_float2int(s->out_gain), s->counter[ch],
                         HAVE_BIGENDIAN, &next))
        return false;
    s->counter[ch] = next;
    *next_phase = *next_cursor = 0;
    return true;
}

static int64_t chorus_end_pts(AVFilterLink *link, int64_t pts, unsigned count, bool keep_unknown)
{
    uint64_t next;
    int64_t duration = av_rescale_q(count, (AVRational){1, link->sample_rate}, link->time_base);
    vive_chorus_pts(pts, duration, keep_unknown, &next);
    return (int64_t)next;
}

static void chorus_commit(AVFilterLink *link, AVFrame *in, uint64_t phase, uint64_t cursor)
{
    ChorusContext *s = link->dst->priv;
    s->next_pts = chorus_end_pts(link, in->pts, in->nb_samples, false);
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    static const ViveDelayFrameOps ops = { chorus_plane, chorus_commit };
    return ff_vive_delay_frame(link, in, in->ch_layout.nb_channels, 0, 0, &ops);
}

bool vde_chorus_request(uint64_t output, uint64_t *status)
{
    AVFilterLink *out = (AVFilterLink *)(uintptr_t)output;
    *status = ff_request_frame(out->src->inputs[0]);
    return true;
}

bool vde_chorus_tail(uint64_t output, uint64_t count, uint64_t *raw)
{
    AVFrame *tail = ff_get_audio_buffer((AVFilterLink *)(uintptr_t)output, count);
    if (!tail)
        return false;
    *raw = (uintptr_t)tail;
    return true;
}

bool vde_chorus_stamp(uint64_t output, uint64_t raw, uint64_t count, uint64_t remaining)
{
    AVFilterLink *out = (AVFilterLink *)(uintptr_t)output;
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    ChorusContext *s = out->src->priv;
    s->fade_out = remaining;
    av_samples_set_silence(frame->extended_data, 0, frame->nb_samples, out->ch_layout.nb_channels, frame->format);
    frame->pts = s->next_pts;
    s->next_pts = chorus_end_pts(out, s->next_pts, count, true);
    return true;
}

bool vde_chorus_push(uint64_t output, uint64_t raw, uint64_t *status)
{
    AVFilterLink *out = (AVFilterLink *)(uintptr_t)output;
    *status = filter_frame(out->src->inputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}

static int request_frame(AVFilterLink *out)
{
    ChorusContext *s = out->src->priv;
    uint64_t status;
    if (!vive_chorus_drain((uintptr_t)out, out->src->is_disabled, s->fade_out, AVERROR_EOF,
                           AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    ChorusContext *s = ctx->priv;
    av_freep(&s->delays);
    av_freep(&s->decays);
    av_freep(&s->speeds);
    av_freep(&s->depths);
    if (s->chorusbuf)
        av_freep(&s->chorusbuf[0]);
    av_freep(&s->chorusbuf);
    av_freep(&s->phases);
    av_freep(&s->counter);
    av_freep(&s->waves);
    av_freep(&s->taps);
}
