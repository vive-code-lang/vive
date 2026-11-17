/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_reverse.h"

static AVFilterContext *vrev_context(uint64_t ctx) { return (AVFilterContext *)(uintptr_t)ctx; }
static AVFrame *vrev_frame(uint64_t frame)         { return (AVFrame *)(uintptr_t)frame; }
static ReverseContext *vrev_queue(uint64_t ctx)    { return vrev_context(ctx)->priv; }

bool vrev_reserve(uint64_t ctx, uint64_t count)
{
    ReverseContext *s = vrev_queue(ctx);
    void *entries = av_realloc_array(s->entries, count, sizeof(*s->entries));
    if (!entries)
        return false;
    s->entries = entries;
    s->capacity = count;
    return true;
}

bool vrev_capacity(uint64_t ctx, uint64_t *count)
{
    *count = vrev_queue(ctx)->capacity;
    return true;
}

bool vrev_stash(uint64_t ctx, uint64_t slot, uint64_t raw)
{
    AVFrame *frame = vrev_frame(raw);
    vrev_queue(ctx)->entries[slot] = (struct ReverseEntry){ frame, frame->pts, frame->duration };
    return true;
}

bool vrev_take(uint64_t ctx, uint64_t slot, uint64_t *raw)
{
    struct ReverseEntry *entry = &vrev_queue(ctx)->entries[slot];
    *raw = (uintptr_t)entry->frame;
    entry->frame = NULL;
    return true;
}

bool vrev_time(uint64_t ctx, uint64_t slot, uint64_t *pts, uint64_t *duration)
{
    const struct ReverseEntry *entry = &vrev_queue(ctx)->entries[slot];
    *pts = entry->pts;
    *duration = entry->duration;
    return true;
}

bool vrev_stamp(uint64_t raw, uint64_t pts, uint64_t duration)
{
    AVFrame *frame = vrev_frame(raw);
    frame->pts = pts;
    frame->duration = duration;
    return true;
}

bool vrev_free_slot(uint64_t ctx, uint64_t slot)
{
    av_frame_free(&vrev_queue(ctx)->entries[slot].frame);
    return true;
}

bool vrev_free_table(uint64_t ctx)
{
    av_freep(&vrev_queue(ctx)->entries);
    return true;
}

bool vrev_release(uint64_t raw)
{
    AVFrame *frame = vrev_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vrev_submit(uint64_t ctx, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(vrev_context(ctx)->outputs[0], vrev_frame(raw));
    return true;
}

bool vrev_pull(uint64_t ctx, uint64_t *status)
{
    *status = ff_request_frame(vrev_context(ctx)->inputs[0]);
    return true;
}

bool vrev_geometry(uint64_t raw, uint64_t *samples, uint64_t *planar, uint64_t *channels, uint64_t *width)
{
    AVFrame *frame = vrev_frame(raw);
    *samples = frame->nb_samples;
    *planar = av_sample_fmt_is_planar(frame->format);
    *channels = frame->ch_layout.nb_channels;
    *width = av_get_bytes_per_sample(frame->format);
    return true;
}

bool vrev_reverse_plane(uint64_t raw, uint64_t plane, uint64_t stride)
{
    AVFrame *frame = vrev_frame(raw);
    return vive_reverse_samples(frame->extended_data[plane], frame->nb_samples * (size_t)stride, stride);
}

static av_cold int init(AVFilterContext *ctx)
{
    uint64_t code;
    return vive_reverse_init((uintptr_t)ctx, DEFAULT_LENGTH, AVERROR(ENOMEM), &code) ? (int)(int64_t)code : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    ReverseContext *s = ctx->priv;
    vive_reverse_uninit((uintptr_t)ctx, s->state, sizeof(s->state));
}

static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    ReverseContext *s = in->dst->priv;
    uint64_t code;
    return vive_reverse_push((uintptr_t)in->dst, s->state, sizeof(s->state), (uintptr_t)frame,
                             AVERROR(ENOMEM), &code) ? (int)(int64_t)code : AVERROR_BUG;
}

static int vrev_request(AVFilterLink *out, bool audio)
{
    ReverseContext *s = out->src->priv;
    uint64_t code;
    return vive_reverse_request((uintptr_t)out->src, s->state, sizeof(s->state), audio,
                                AVERROR_EOF, &code) ? (int)(int64_t)code : AVERROR_BUG;
}

#if CONFIG_REVERSE_FILTER
static int request_frame(AVFilterLink *out) { return vrev_request(out, false); }
#endif
#if CONFIG_AREVERSE_FILTER
static int areverse_request_frame(AVFilterLink *out) { return vrev_request(out, true); }
#endif
