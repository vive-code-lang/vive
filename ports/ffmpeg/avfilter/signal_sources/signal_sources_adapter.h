/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "source_link.h"
#include "libavutil/random_seed.h"

typedef struct ViveSourceFormats {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
    int rate;
    const AVChannelLayout *requested;
} ViveSourceFormats;

int ff_vive_source_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out,
                           int rate, const AVChannelLayout *requested, enum ViveSignalKind kind)
{
    ViveSourceFormats formats = { ctx, in, out, rate, requested };
    uint64_t status;
    return vive_source_formats((uintptr_t)&formats, kind, &status) ? (int)(int64_t)status : AVERROR_BUG;
}

bool vss_sample_format(uint64_t handle, uint64_t fmt, uint64_t *status)
{
    ViveSourceFormats *q = (ViveSourceFormats *)(uintptr_t)handle;
    static const enum AVSampleFormat kinds[] = { AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_DBL };
    const enum AVSampleFormat fmts[] = { kinds[fmt], AV_SAMPLE_FMT_NONE };
    *status = ff_set_sample_formats_from_list2(q->ctx, q->in, q->out, fmts);
    return true;
}

bool vss_sample_rate(uint64_t handle, uint64_t *status)
{
    ViveSourceFormats *q = (ViveSourceFormats *)(uintptr_t)handle;
    const int rates[] = { q->rate, -1 };
    *status = ff_set_common_samplerates_from_list2(q->ctx, q->in, q->out, rates);
    return true;
}

bool vss_layout(uint64_t handle, uint64_t mono, uint64_t *status)
{
    ViveSourceFormats *q = (ViveSourceFormats *)(uintptr_t)handle;
    AVChannelLayout layouts[] = { AV_CHANNEL_LAYOUT_MONO, {0} };
    if (!mono)
        layouts[0] = *q->requested;
    *status = ff_set_common_channel_layouts_from_list2(q->ctx, q->in, q->out, layouts);
    return true;
}

int ff_vive_source_clock(int64_t *duration, int rate, enum ViveSignalKind kind)
{
    uint64_t samples;
    if (!vive_source_duration(*duration, rate, kind, &samples))
        return AVERROR_BUG;
    *duration = samples;
    return 0;
}

bool vss_entropy(uint64_t *value)
{
    *value = av_get_random_seed();
    return true;
}

static ViveSourceLink *vss_link(uint64_t handle)
{
    return (ViveSourceLink *)(uintptr_t)handle;
}

bool vss_fmod(uint64_t bits, uint64_t divisor, uint64_t *out)
{
    *out = av_double2int(fmod(av_int2double(bits), av_int2double(divisor)));
    return true;
}

bool vss_invalid_request(uint64_t handle, uint64_t value)
{
    av_log(vss_link(handle)->out->src, AV_LOG_WARNING,
           "nb samples expression evaluated to %d, defaulting to 1024\n", (int)value);
    return true;
}

bool vss_eof(uint64_t handle, uint64_t pts)
{
    ff_outlink_set_status(vss_link(handle)->out, AVERROR_EOF, pts);
    return true;
}

bool vss_allocate(uint64_t handle, uint64_t count, uint64_t *raw)
{
    AVFrame *frame = ff_get_audio_buffer(vss_link(handle)->out, count);
    *raw = (uintptr_t)frame;
    return frame != NULL;
}

bool vss_generate(uint64_t handle, uint64_t raw)
{
    ViveSourceLink *link = vss_link(handle);
    return !link->generate || link->generate(link->out->src, (AVFrame *)(uintptr_t)raw);
}

bool vss_free(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool vss_deliver(uint64_t handle, uint64_t raw, uint64_t pts, uint64_t next, uint64_t *status)
{
    ViveSourceLink *link = vss_link(handle);
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    frame->pts = pts;
    *link->pts = next;
    *status = ff_filter_frame(link->out, frame);
    return true;
}
