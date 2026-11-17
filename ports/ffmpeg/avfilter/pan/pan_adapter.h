/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Copyright (c) 2002 Anders Johansson, 2011 Clément Bœsch and Nicolas George. */
#include <limits.h>
#include "libavutil/intfloat.h"
#include "vive_pan.h"

typedef struct {
    AVFilterContext *ctx;
    char *text;
} VPanParser;

static VPanParser *vpan_parser(uint64_t raw) { return (VPanParser *)(uintptr_t)raw; }
static AVFilterLink *vpan_link(uint64_t raw) { return (AVFilterLink *)(uintptr_t)raw; }
static AVFrame *vpan_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vpan_layout(uint64_t job, uint64_t start, uint64_t *channels, uint64_t *code)
{
    VPanParser *p = vpan_parser(job);
    PanContext *s = p->ctx->priv;
    *code = ff_parse_channel_layout(&s->out_channel_layout, &s->nb_output_channels, p->text + start, p->ctx);
    *channels = s->nb_output_channels;
    return true;
}

bool vpan_name(uint64_t job, uint64_t start, uint64_t length, uint64_t *id)
{
    char name[8];
    memcpy(name, vpan_parser(job)->text + start, length);
    name[length] = 0;
    *id = av_channel_from_string(name);
    return true;
}

bool vpan_output_index(uint64_t job, uint64_t id, uint64_t *index)
{
    PanContext *s = vpan_parser(job)->ctx->priv;
    *index = av_channel_layout_index_from_channel(&s->out_channel_layout, id);
    return true;
}

bool vpan_scan_gain(uint64_t job, uint64_t start, uint64_t *bits, uint64_t *end)
{
    double value = 1.;
    int length = 0;
    /* The second %n includes an optional star after the coefficient. */
    if (sscanf(vpan_parser(job)->text + start, "%lf%n *%n", &value, &length, &length) < 1)
        length = 0;
    *bits = av_double2int(value);
    *end = start + length;
    return true;
}

bool vpan_limit(uint64_t link)
{
    av_log(vpan_link(link)->dst, AV_LOG_ERROR,
           "af_pan supports a maximum of %d channels. Feel free to ask for a higher limit.\n", MAX_CHANNELS);
    return true;
}

bool vpan_message(uint64_t job, uint64_t kind, uint64_t pos, uint64_t arg)
{
    VPanParser *p = vpan_parser(job);
    const char *at = p->text ? p->text + pos : "";
    switch (kind) {
    case 0: av_log(p->ctx, AV_LOG_ERROR, "pan filter needs a channel layout and a set of channel definitions as parameter\n"); break;
    case 1: av_log(p->ctx, AV_LOG_ERROR, "Channel layout not specified\n"); break;
    case 2: av_log(p->ctx, AV_LOG_ERROR, "af_pan supports a maximum of %d channels. Feel free to ask for a higher limit.\n", MAX_CHANNELS); break;
    case 3: av_log(p->ctx, AV_LOG_ERROR, "Expected out channel name, got \"%.8s\"\n", at); break;
    case 4: av_log(p->ctx, AV_LOG_ERROR, "Channel \"%.8s\" does not exist in the chosen layout\n", at); break;
    case 5: av_log(p->ctx, AV_LOG_ERROR, "Invalid out channel name \"%.8s\"\n", at); break;
    case 6: av_log(p->ctx, AV_LOG_ERROR, "Can not reference out channel %d twice\n", (int)arg); break;
    case 7: av_log(p->ctx, AV_LOG_ERROR, "Syntax error after channel name in \"%.8s\"\n", at); break;
    case 8: av_log(p->ctx, AV_LOG_ERROR, "Expected in channel name, got \"%.8s\"\n", at); break;
    case 9: av_log(p->ctx, AV_LOG_ERROR, "Can not mix named and numbered channels\n"); break;
    case 10: av_log(p->ctx, AV_LOG_ERROR, "Can not reference in channel %d twice\n", (int)arg); break;
    case 11: av_log(p->ctx, AV_LOG_ERROR, "Syntax error near \"%.8s\"\n", at); break;
    }
    return true;
}

bool vpan_options(uint64_t job, uint64_t norm, uint64_t named)
{
    PanContext *s = vpan_parser(job)->ctx->priv;
    s->need_renorm = norm;
    s->need_renumber = named;
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    PanContext *s = ctx->priv;
    VPanParser p = { ctx, av_strdup(s->args) };
    uint64_t code, pure;
    if (s->args && !p.text)
        return AVERROR(ENOMEM);
    bool ok = vive_pan_init((uintptr_t)&p, (uint8_t *)p.text, p.text ? strlen(p.text) + 1 : 0,
                            (uint8_t *)s->gain, sizeof(s->gain), s->args != NULL, sizeof(long) * CHAR_BIT,
                            HAVE_BIGENDIAN, AVERROR(EINVAL), AVERROR_PATCHWELCOME, &code);
    av_free(p.text);
    if (!ok)
        return AVERROR_BUG;
    if (code)
        return (int)(int64_t)code;
    if (!vive_pan_pure((const uint8_t *)s->gain, sizeof(s->gain), s->nb_output_channels, HAVE_BIGENDIAN, &pure))
        return AVERROR_BUG;
    s->pure_gains = pure;
    return 0;
}

bool vpan_input_index(uint64_t link, uint64_t id, uint64_t *index)
{
    *index = av_channel_layout_index_from_channel(&vpan_link(link)->ch_layout, id);
    return true;
}

bool vpan_allocate(uint64_t link, uint64_t *code)
{
    AVFilterLink *in = vpan_link(link);
    PanContext *s = in->dst->priv;
    *code = swr_alloc_set_opts2(&s->swr, &s->out_channel_layout, in->format, in->sample_rate,
                                &in->ch_layout, in->format, in->sample_rate, 0, in->dst);
    return true;
}

bool vpan_set_mapping(uint64_t link)
{
    PanContext *s = vpan_link(link)->dst->priv;
    av_opt_set_chlayout(s->swr, "uchl", &s->out_channel_layout, 0);
    swr_set_channel_mapping(s->swr, s->channel_map);
    return true;
}

bool vpan_set_matrix(uint64_t link)
{
    PanContext *s = vpan_link(link)->dst->priv;
    swr_set_matrix(s->swr, s->gain[0], MAX_CHANNELS);
    return true;
}

bool vpan_swr_init(uint64_t link, uint64_t *code)
{
    PanContext *s = vpan_link(link)->dst->priv;
    *code = swr_init(s->swr);
    return true;
}

bool vpan_degenerate(uint64_t link)
{
    av_log(vpan_link(link)->dst, AV_LOG_WARNING, "Degenerate coefficients while renormalizing\n");
    return true;
}

bool vpan_log_row(uint64_t link, uint64_t row)
{
    AVFilterLink *in = vpan_link(link);
    PanContext *s = in->dst->priv;
    char buf[1024], *cur = buf;
    for (int i = 0; i < in->ch_layout.nb_channels; i++) {
        size_t room = buf + sizeof(buf) - cur;
        int n = snprintf(cur, room, "%s%.3g i%d", i ? " + " : "", s->gain[row][i], i);
        cur += FFMIN(room, n);
    }
    av_log(in->dst, AV_LOG_VERBOSE, "o%d = %s\n", (int)row, buf);
    return true;
}

bool vpan_log_mapping(uint64_t link)
{
    AVFilterContext *ctx = vpan_link(link)->dst;
    PanContext *s = ctx->priv;
    av_log(ctx, AV_LOG_INFO, "Pure channel mapping detected:");
    for (int row = 0; row < s->nb_output_channels; row++) {
        if (s->channel_map[row] < 0) av_log(ctx, AV_LOG_INFO, " M");
        else av_log(ctx, AV_LOG_INFO, " %d", s->channel_map[row]);
    }
    av_log(ctx, AV_LOG_INFO, "\n");
    return true;
}

static int config_props(AVFilterLink *in)
{
    PanContext *s = in->dst->priv;
    uint64_t code;
    bool ok = vive_pan_config((uintptr_t)in, (uint8_t *)s->gain, sizeof(s->gain),
                              (uint8_t *)s->channel_map, sizeof(s->channel_map),
                              in->ch_layout.nb_channels, s->nb_output_channels, s->need_renumber,
                              s->need_renorm, s->pure_gains, HAVE_BIGENDIAN, AVERROR(ENOMEM),
                              AVERROR_PATCHWELCOME, &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}

bool vpan_output(uint64_t link, uint64_t input, uint64_t *raw)
{
    AVFrame *out = ff_get_audio_buffer(vpan_link(link)->dst->outputs[0], vpan_frame(input)->nb_samples);
    *raw = (uintptr_t)out;
    return out != NULL;
}

bool vpan_convert(uint64_t link, uint64_t input, uint64_t output)
{
    PanContext *s = vpan_link(link)->dst->priv;
    AVFrame *src = vpan_frame(input), *dst = vpan_frame(output);
    swr_convert(s->swr, dst->extended_data, src->nb_samples, (void *)src->extended_data, src->nb_samples);
    return true;
}

bool vpan_properties(uint64_t input, uint64_t output)
{
    av_frame_copy_props(vpan_frame(output), vpan_frame(input));
    return true;
}

bool vpan_copy_layout(uint64_t link, uint64_t output, uint64_t *code)
{
    *code = av_channel_layout_copy(&vpan_frame(output)->ch_layout, &vpan_link(link)->dst->outputs[0]->ch_layout);
    return true;
}

bool vpan_free_frame(uint64_t raw)
{
    AVFrame *f = vpan_frame(raw);
    av_frame_free(&f);
    return true;
}

bool vpan_send(uint64_t link, uint64_t raw, uint64_t *code)
{
    *code = ff_filter_frame(vpan_link(link)->dst->outputs[0], vpan_frame(raw));
    return true;
}

static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    uint64_t code;
    return vive_pan_frame((uintptr_t)in, (uintptr_t)frame, AVERROR(ENOMEM), &code) ? (int)(int64_t)code : AVERROR_BUG;
}

typedef struct {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
    AVFilterChannelLayouts *layouts;
} VPanFormats;

bool vpan_input_counts(uint64_t job, uint64_t *code)
{
    VPanFormats *q = (VPanFormats *)(uintptr_t)job;
    *code = ff_channel_layouts_ref(ff_all_channel_counts(), &q->in[0]->channel_layouts);
    return true;
}

bool vpan_output_layout(uint64_t job, uint64_t *code)
{
    VPanFormats *q = (VPanFormats *)(uintptr_t)job;
    PanContext *s = q->ctx->priv;
    *code = ff_add_channel_layout(&q->layouts, &s->out_channel_layout);
    return true;
}

bool vpan_output_ref(uint64_t job, uint64_t *code)
{
    VPanFormats *q = (VPanFormats *)(uintptr_t)job;
    *code = ff_channel_layouts_ref(q->layouts, &q->out[0]->channel_layouts);
    return true;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    VPanFormats q = { ctx, in, out, NULL };
    uint64_t code;
    return vive_pan_formats((uintptr_t)&q, &code) ? (int)(int64_t)code : AVERROR_BUG;
}

bool vpan_free_swr(uint64_t job)
{
    PanContext *s = ((AVFilterContext *)(uintptr_t)job)->priv;
    swr_free(&s->swr);
    return true;
}

bool vpan_free_layout(uint64_t job)
{
    PanContext *s = ((AVFilterContext *)(uintptr_t)job)->priv;
    av_channel_layout_uninit(&s->out_channel_layout);
    return true;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    vive_pan_uninit((uintptr_t)ctx);
}
