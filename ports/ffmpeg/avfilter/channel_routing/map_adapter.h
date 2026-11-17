/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Copyright (c) 2012 Google, Inc. */
#include "map.h"
#include <limits.h>

static AVFilterContext *vcm_context(uint64_t raw)
{
    return (AVFilterContext *)(uintptr_t)raw;
}

bool vcm_channel_name(uint64_t raw, uint64_t start, uint64_t *out)
{
    ChannelMapContext *s = vcm_context(raw)->priv;
    int id = av_channel_from_string(s->mapping_str + start);
    *out = id;
    return id >= 0;
}

bool vcm_layout_from_mask(uint64_t raw, uint64_t mask, uint64_t *actual)
{
    ChannelMapContext *s = vcm_context(raw)->priv;
    av_channel_layout_from_mask(&s->output_layout, mask);
    *actual = s->output_layout.nb_channels;
    return true;
}

bool vcm_default_layout(uint64_t raw, uint64_t count, uint64_t *actual)
{
    ChannelMapContext *s = vcm_context(raw)->priv;
    av_channel_layout_default(&s->output_layout, count);
    *actual = s->output_layout.nb_channels;
    return true;
}

bool vcm_index_of(uint64_t raw, uint64_t input, uint64_t channel, uint64_t *index)
{
    AVFilterContext *ctx = vcm_context(raw);
    ChannelMapContext *s = ctx->priv;
    const AVChannelLayout *layout = input ? &ctx->inputs[0]->ch_layout : &s->output_layout;
    *index = av_channel_layout_index_from_channel(layout, channel);
    return true;
}

bool vcm_report(uint64_t raw, uint64_t kind, uint64_t row, uint64_t index, uint64_t channel)
{
    AVFilterContext *ctx = vcm_context(raw);
    ChannelMapContext *s = ctx->priv;
    char layout[256], name[64];
    const char *dir = kind == 5 ? "in" : "out";
    av_channel_layout_describe(kind == 5 ? &ctx->inputs[0]->ch_layout : &s->output_layout,
                               layout, sizeof(layout));
    switch (kind) {
    case 0: av_log(ctx, AV_LOG_ERROR, "Failed to parse channel map\n"); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "Output channel layout %s does not match the number of channels mapped %d.\n", layout, (int)row); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "Output channel layout is not set and cannot be guessed from the maps.\n"); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "Mapping %d assigns channel #%d twice in output layout '%s'.\n", 1 + (int)row, (int)index, layout); break;
    default:
        if ((int64_t)channel >= 0) {
            av_channel_name(name, sizeof(name), channel);
            av_log(ctx, AV_LOG_ERROR, "%sput channel '%s' not available from %sput layout '%s'\n", dir, name, dir, layout);
        } else {
            av_log(ctx, AV_LOG_ERROR, "%sput channel #%d not available from %sput layout '%s'\n", dir, (int)index, dir, layout);
        }
    }
    return true;
}

static av_cold int channelmap_init(AVFilterContext *ctx)
{
    ChannelMapContext *s = ctx->priv;
    uint8_t *spec = (uint8_t *)s->mapping_str;
    size_t length = spec ? strlen(s->mapping_str) : 0;
    uint64_t mode, count, result;
    if (!vive_channelmap_mode(spec, length, spec != NULL, s->output_layout.nb_channels, &mode, &count))
        return AVERROR_BUG;
    s->mode = mode;
    s->nch  = count;
    s->map = av_calloc(count, 12);
    if (!s->map)
        return AVERROR(ENOMEM);
    if (!vive_channelmap_init((uintptr_t)ctx, spec, length, s->map, 12 * count, mode, count,
                              s->output_layout.nb_channels, sizeof(long) * CHAR_BIT, AVERROR(EINVAL), &result))
        return AVERROR_BUG;
    return (int)(int64_t)result;
}

bool vcm_allocate_planes(uint64_t raw, uint64_t count)
{
    ChannelMapContext *s = vcm_context(raw)->priv;
    av_freep(&s->source_planes);
    s->source_planes = av_calloc(count, sizeof(*s->source_planes));
    return s->source_planes != NULL;
}

static int channelmap_config_input(AVFilterLink *inlink)
{
    AVFilterContext *ctx = inlink->dst;
    ChannelMapContext *s = ctx->priv;
    uint64_t result;
    if (!vive_channelmap_config((uintptr_t)ctx, s->map, 12 * (size_t)s->nch, s->nch, s->mode,
                                inlink->ch_layout.nb_channels, AVERROR(EINVAL), AVERROR(ENOMEM), &result))
        return AVERROR_BUG;
    return (int)(int64_t)result;
}

typedef struct {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
    AVFilterChannelLayouts *layouts;
} VCMFormats;

bool vcm_planar_formats(uint64_t raw, uint64_t *ret)
{
    VCMFormats *q = (VCMFormats *)(uintptr_t)raw;
    *ret = ff_set_common_formats2(q->ctx, q->in, q->out, ff_planar_sample_fmts());
    return true;
}

bool vcm_output_layout(uint64_t raw, uint64_t *ret)
{
    VCMFormats *q = (VCMFormats *)(uintptr_t)raw;
    ChannelMapContext *s = q->ctx->priv;
    *ret = ff_add_channel_layout(&q->layouts, &s->output_layout);
    return true;
}

bool vcm_output_layout_ref(uint64_t raw, uint64_t *ret)
{
    VCMFormats *q = (VCMFormats *)(uintptr_t)raw;
    *ret = ff_channel_layouts_ref(q->layouts, &q->out[0]->channel_layouts);
    return true;
}

static int channelmap_query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    VCMFormats q = { ctx, in, out, NULL };
    uint64_t result;
    return vive_channelmap_formats((uintptr_t)&q, &result) ? (int)(int64_t)result : AVERROR_BUG;
}

typedef struct {
    ChannelMapContext *s;
    AVFrame *frame;
    AVFilterLink *in, *out;
} VCMFrame;

static VCMFrame *vcm_frame(uint64_t raw)
{
    return (VCMFrame *)(uintptr_t)raw;
}

bool vcm_snapshot(uint64_t raw)
{
    VCMFrame *f = vcm_frame(raw);
    memcpy(f->s->source_planes, f->frame->extended_data, f->in->ch_layout.nb_channels * sizeof(*f->s->source_planes));
    return true;
}

bool vcm_extended(uint64_t raw, uint64_t count)
{
    AVFrame *f = vcm_frame(raw)->frame;
    uint8_t **planes = av_calloc(count, sizeof(*planes));
    if (!planes)
        return false;
    if (f->extended_data != f->data)
        av_free(f->extended_data);
    f->extended_data = planes;
    return true;
}

bool vcm_inline(uint64_t raw)
{
    AVFrame *f = vcm_frame(raw)->frame;
    av_free(f->extended_data);
    f->extended_data = f->data;
    return true;
}

bool vcm_assign(uint64_t raw, uint64_t output, uint64_t input)
{
    VCMFrame *f = vcm_frame(raw);
    f->frame->extended_data[output] = f->s->source_planes[input];
    return true;
}

bool vcm_mirror(uint64_t raw, uint64_t count)
{
    AVFrame *f = vcm_frame(raw)->frame;
    memcpy(f->data, f->extended_data, count * sizeof(*f->data));
    return true;
}

bool vcm_copy_layout(uint64_t raw, uint64_t *status)
{
    VCMFrame *f = vcm_frame(raw);
    *status = av_channel_layout_copy(&f->frame->ch_layout, &f->out->ch_layout);
    return true;
}

bool vcm_release(uint64_t raw)
{
    av_frame_free(&vcm_frame(raw)->frame);
    return true;
}

bool vcm_deliver(uint64_t raw, uint64_t *status)
{
    VCMFrame *f = vcm_frame(raw);
    *status = ff_filter_frame(f->out, f->frame);
    return true;
}

static int channelmap_filter_frame(AVFilterLink *in, AVFrame *frame)
{
    VCMFrame f = { in->dst->priv, frame, in, in->dst->outputs[0] };
    uint64_t result;
    if (!vive_channelmap_frame((uintptr_t)&f, f.s->map, 12 * (size_t)f.s->nch, in->ch_layout.nb_channels,
                               f.s->nch, FF_ARRAY_ELEMS(frame->data), frame->extended_data != frame->data,
                               AVERROR(ENOMEM), &result))
        return AVERROR_BUG;
    return (int)(int64_t)result;
}
