/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIR_ADAPTER_H
#define VIVE_FIR_ADAPTER_H
#include "vive_fir_stream.h"
#include "libavfilter/audio.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/filters.h"
#include "libavfilter/formats.h"

typedef struct ViveFirRun {
    AVFilterContext *ctx;
    int64_t *pts;
    bool (*render)(AVFilterContext *, AVFrame *, uint64_t);
} ViveFirRun;

typedef struct ViveFirFormats {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
    const AVChannelLayout *requested;
    int rate;
} ViveFirFormats;

static inline bool vfir_eof(ViveFirRun *run, uint64_t pts)
{
    ff_outlink_set_status(run->ctx->outputs[0], AVERROR_EOF, pts);
    return true;
}
static inline bool vfir_get(ViveFirRun *run, uint64_t count, uint64_t *raw)
{
    AVFrame *frame = ff_get_audio_buffer(run->ctx->outputs[0], count);
    *raw = (uintptr_t)frame;
    return frame != NULL;
}
static inline bool vfir_free(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}
static inline bool vfir_fill(ViveFirRun *run, uint64_t raw, uint64_t pts)
{
    return run->render(run->ctx, (AVFrame *)(uintptr_t)raw, pts);
}
static inline bool vfir_send(ViveFirRun *run, uint64_t raw, uint64_t pts, uint64_t next, uint64_t *status)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    frame->pts = pts;
    *run->pts = next;
    *status = ff_filter_frame(run->ctx->outputs[0], frame);
    return true;
}
static inline bool vfir_format(ViveFirFormats *q, uint64_t planar, uint64_t *status)
{
    const enum AVSampleFormat fmts[] = { planar ? AV_SAMPLE_FMT_FLTP : AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_NONE };
    *status = ff_set_sample_formats_from_list2(q->ctx, q->in, q->out, fmts);
    return true;
}
static inline bool vfir_layout(ViveFirFormats *q, uint64_t *status)
{
    AVChannelLayout layouts[] = { AV_CHANNEL_LAYOUT_MONO, {0} };
    if (q->requested)
        layouts[0] = *q->requested;
    *status = ff_set_common_channel_layouts_from_list2(q->ctx, q->in, q->out, layouts);
    return true;
}
static inline bool vfir_rate(ViveFirFormats *q, uint64_t *status)
{
    const int rates[] = { q->rate, -1 };
    *status = ff_set_common_samplerates_from_list2(q->ctx, q->in, q->out, rates);
    return true;
}

#define VIVE_FIR_HOST(tag) \
bool ff_vive_fir_##tag##_eof(uint64_t h, uint64_t pts) \
{ return vfir_eof((ViveFirRun *)(uintptr_t)h, pts); } \
bool ff_vive_fir_##tag##_get(uint64_t h, uint64_t n, uint64_t *raw) \
{ return vfir_get((ViveFirRun *)(uintptr_t)h, n, raw); } \
bool ff_vive_fir_##tag##_fill(uint64_t h, uint64_t raw, uint64_t pts) \
{ return vfir_fill((ViveFirRun *)(uintptr_t)h, raw, pts); } \
bool ff_vive_fir_##tag##_free(uint64_t raw) { return vfir_free(raw); } \
bool ff_vive_fir_##tag##_send(uint64_t h, uint64_t raw, uint64_t pts, uint64_t next, uint64_t *status) \
{ return vfir_send((ViveFirRun *)(uintptr_t)h, raw, pts, next, status); } \
bool ff_vive_fir_##tag##_format(uint64_t h, uint64_t planar, uint64_t *status) \
{ return vfir_format((ViveFirFormats *)(uintptr_t)h, planar, status); } \
bool ff_vive_fir_##tag##_layout(uint64_t h, uint64_t *status) \
{ return vfir_layout((ViveFirFormats *)(uintptr_t)h, status); } \
bool ff_vive_fir_##tag##_rate(uint64_t h, uint64_t *status) \
{ return vfir_rate((ViveFirFormats *)(uintptr_t)h, status); }

#define VIVE_FIR_SOURCE(label, tag, type, total, declared_layout, planar, fill) \
static int label##_fir_activate(AVFilterContext *ctx) \
{ \
    type *s = ctx->priv; \
    ViveFirRun run = { ctx, &s->pts, fill }; \
    uint64_t status; \
    return vive_##tag##_activate((uintptr_t)&run, s->pts, s->total, s->nb_samples, \
             ff_outlink_frame_wanted(ctx->outputs[0]), FFERROR_NOT_READY, AVERROR(ENOMEM), \
             AVERROR_BUG, &status) ? (int)(int64_t)status : AVERROR_BUG; \
} \
static int label##_fir_query(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out) \
{ \
    const type *s = ctx->priv; \
    ViveFirFormats q = { ctx, in, out, declared_layout, s->sample_rate }; \
    uint64_t status; \
    return vive_##tag##_formats((uintptr_t)&q, planar, &status) ? (int)(int64_t)status : AVERROR_BUG; \
}

#define VIVE_FIR_TABLE_SOURCE(label, tag, type, total, taps) \
static bool label##_fir_fill(AVFilterContext *ctx, AVFrame *frame, uint64_t start) \
{ \
    const type *s = ctx->priv; \
    return vive_##tag##_copy((const uint8_t *)s->taps, (size_t)s->total * sizeof(float), \
                             frame->data[0], (size_t)frame->nb_samples * sizeof(float), start); \
} \
VIVE_FIR_SOURCE(label, tag, type, total, NULL, 0, label##_fir_fill)
#endif
