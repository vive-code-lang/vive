/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <delay.h>
#include <delay_options_api.h>
#include "libavutil/intfloat.h"

typedef struct VADOptions {
    AVFilterLink *link;
    AudioDelayContext *s;
    const char *arguments;
    char *copy, *first, *save;
} VADOptions;

static VADOptions *vad_options(uint64_t cursor)
{
    return (VADOptions *)(uintptr_t)cursor;
}

bool vad_opt_next(uint64_t cursor, uint64_t *token)
{
    VADOptions *o = vad_options(cursor);
    *token = (uintptr_t)av_strtok(o->first, "|", &o->save);
    o->first = NULL;
    return true;
}

bool vad_opt_integer(uint64_t token, uint64_t *integer, uint64_t *suffix)
{
    int64_t value = 0;
    char type = 0;
    int fields = av_sscanf((const char *)(uintptr_t)token, "%"SCNd64"%c", &value, &type);
    *integer = value;
    *suffix = fields == 2 ? (unsigned char)type : 0;
    return true;
}

bool vad_opt_float(uint64_t token, uint64_t *bits)
{
    float value;
    if (av_sscanf((const char *)(uintptr_t)token, "%f", &value) != 1)
        return false;
    *bits = av_float2int(value);
    return true;
}

bool vad_opt_signed(uint64_t bits, uint64_t *amount)
{
    *amount = (int64_t)av_int2float((uint32_t)bits);
    return true;
}

bool vad_opt_report(uint64_t cursor, uint64_t reason)
{
    static const char *const messages[] = {
        "Invalid syntax for delay.", "Delay must be non negative number.", "Requested delay is too big.",
    };
    av_log(vad_options(cursor)->link->dst, AV_LOG_ERROR, "%s\n", messages[reason]);
    return true;
}

bool vad_opt_prepare(uint64_t cursor)
{
    VADOptions *o = vad_options(cursor);
    AudioDelayContext *s = o->s;
    s->next_pts = AV_NOPTS_VALUE;
    s->chandelay = av_calloc(o->link->ch_layout.nb_channels, sizeof(*s->chandelay));
    if (!s->chandelay)
        return false;
    s->nb_delays = o->link->ch_layout.nb_channels;
    s->block_align = av_get_bytes_per_sample(o->link->format);
    return true;
}

bool vad_opt_duplicate(uint64_t cursor, uint64_t prefix)
{
    VADOptions *o = vad_options(cursor);
    o->copy = av_strdup(o->arguments);
    if (!o->copy)
        return false;
    o->first = o->copy + (prefix ? 4 : 0);
    return true;
}

bool vad_opt_read(uint64_t cursor, uint64_t channel, uint64_t *amount)
{
    *amount = vad_options(cursor)->s->chandelay[channel].delay;
    return true;
}

bool vad_opt_write(uint64_t cursor, uint64_t channel, uint64_t amount)
{
    vad_options(cursor)->s->chandelay[channel].delay = amount;
    return true;
}

bool vad_opt_padding(uint64_t cursor, uint64_t padding)
{
    VADOptions *o = vad_options(cursor);
    o->s->padding = padding;
    if (padding)
        o->s->offset = av_rescale_q(padding, av_make_q(1, o->link->sample_rate), o->link->time_base);
    return true;
}

bool vad_opt_allocate(uint64_t cursor, uint64_t channel, uint64_t size)
{
    AudioDelayContext *s = vad_options(cursor)->s;
    ChanDelay *d = &s->chandelay[channel];
    d->samples = av_malloc_array(size, s->block_align);
    if (!d->samples)
        return false;
    d->samples_size = size * s->block_align;
    return true;
}

bool vad_opt_clear(uint64_t cursor, uint64_t channel)
{
    ChanDelay *d = &vad_options(cursor)->s->chandelay[channel];
    av_free(d->samples);
    *d = (ChanDelay){ 0 };
    return true;
}

bool vad_opt_resize(uint64_t cursor, uint64_t channel, uint64_t size, uint64_t *status)
{
    VADOptions *o = vad_options(cursor);
    ChanDelay *d = &o->s->chandelay[channel];
    size_t width = o->s->block_align;
    uint8_t *samples = av_fast_realloc(d->samples, &d->samples_size, size * width);
    uint64_t index, used;
    if (!samples) {
        *status = AVERROR(ENOMEM);
        return true;
    }
    d->samples = samples;
    if (!vive_adelay_rearrange(samples, d->samples_size, width,
                               o->link->format == AV_SAMPLE_FMT_U8P ? 0x80 : 0,
                               d->delay, size, d->index, d->delay_index, &index, &used))
        return false;
    d->delay = size;
    d->index = index;
    d->delay_index = used;
    *status = 0;
    return true;
}

static int config_input(AVFilterLink *link)
{
    AudioDelayContext *s = link->dst->priv;
    VADOptions options = { .link = link, .s = s, .first = s->delays };
    uint64_t maximum, status;
    if (!vive_adelay_config((uintptr_t)&options, link->ch_layout.nb_channels, link->sample_rate,
                            s->all, s->max_delay, SIZE_MAX, AVERROR(EINVAL), AVERROR(ENOMEM), &maximum, &status))
        return AVERROR_BUG;
    s->max_delay = maximum;
    return (int)(int64_t)status;
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int res_len, int flags)
{
    AVFilterLink *link = ctx->inputs[0];
    AudioDelayContext *s = ctx->priv;
    VADOptions options = { .link = link, .s = s, .arguments = args };
    uint64_t maximum, status;
    bool known = !strcmp(cmd, "delays");
    bool ok = vive_adelay_command((uintptr_t)&options, known, known && !strncmp(args, "all:", 4),
                                  s->nb_delays, link->sample_rate, s->max_delay,
                                  AVERROR(EINVAL), AVERROR(ENOMEM), AVERROR(ENOSYS), &maximum, &status);
    av_free(options.copy);
    if (!ok)
        return AVERROR_BUG;
    s->max_delay = maximum;
    return (int)(int64_t)status;
}
