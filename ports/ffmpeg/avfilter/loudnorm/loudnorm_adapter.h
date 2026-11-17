/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "meter_adapter.h"

static AVFrame *vln_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vln_controls(uint64_t raw, uint64_t offset, uint64_t ceiling)
{
    LoudNormContext *s = vln_state(raw);
    s->offset = av_int2double(offset);
    s->target_tp = av_int2double(ceiling);
    return true;
}
bool vln_buffer(uint64_t raw, uint64_t which, uint64_t count)
{
    LoudNormContext *s = vln_state(raw);
    uint8_t *buffer = av_malloc_array(count, sizeof(double));
    if (!buffer)
        return false;
    av_free(s->data[which]);
    s->data[which] = buffer;
    s->size[which] = count * sizeof(double);
    return true;
}
bool vln_dispose(uint64_t raw)
{
    LoudNormContext *s = vln_state(raw);
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(s->meter); ++i)
        if (s->meter[i])
            ff_ebur128_destroy(&s->meter[i]);
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(s->data); ++i)
        av_freep(&s->data[i]);
    return true;
}
bool vln_allocate(uint64_t raw, uint64_t count, uint64_t *handle)
{
    AVFrame *frame = ff_get_audio_buffer(vln_context(raw)->outputs[0], count);
    *handle = (uintptr_t)frame;
    return frame != NULL;
}
bool vln_properties(uint64_t in, uint64_t out) { av_frame_copy_props(vln_frame(out), vln_frame(in)); return true; }
bool vln_stamp(uint64_t frame, uint64_t pts) { vln_frame(frame)->pts = pts; return true; }
bool vln_resize(uint64_t frame, uint64_t count) { vln_frame(frame)->nb_samples = count; return true; }
bool vln_release(uint64_t raw)
{
    AVFrame *frame = vln_frame(raw);
    av_frame_free(&frame);
    return true;
}
bool vln_submit(uint64_t raw, uint64_t frame, uint64_t *code)
{
    *code = ff_filter_frame(vln_context(raw)->outputs[0], vln_frame(frame));
    return true;
}
bool vln_render(uint64_t raw, uint64_t input, uint64_t output, uint64_t count, uint64_t *produced)
{
    LoudNormContext *s = vln_state(raw);
    AVFrame *in = vln_frame(input), *out = vln_frame(output);
    size_t channels = in->ch_layout.nb_channels;
    size_t bytes = count * channels * sizeof(double);
    return vive_loudnorm_render(in == out ? NULL : in->data[0], in == out ? 0 : bytes, out->data[0], bytes,
        s->state, sizeof(s->state), s->gains, sizeof(s->gains), s->peak, sizeof(s->peak),
        s->data[0], s->size[0], s->data[1], s->size[1], s->data[2], s->size[2],
        count, channels, HAVE_BIGENDIAN, produced);
}
bool vln_history(uint64_t raw, uint64_t frame)
{
    LoudNormContext *s = vln_state(raw);
    AVFrame *f = vln_frame(frame);
    size_t channels = f->ch_layout.nb_channels;
    return vive_loudnorm_history_frame(s->state, sizeof(s->state), s->data[0], s->size[0],
                                       f->data[0], f->nb_samples * channels * sizeof(double), channels);
}
bool vln_backwards(uint64_t raw, uint64_t *status)
{
    *status = ff_outlink_get_status(vln_context(raw)->outputs[0]);
    return true;
}
bool vln_stop_input(uint64_t raw, uint64_t status)
{
    ff_inlink_set_status(vln_context(raw)->inputs[0], status);
    return true;
}
bool vln_consume(uint64_t raw, uint64_t count, uint64_t *frame, uint64_t *writable,
                 uint64_t *samples, uint64_t *pts, uint64_t *status)
{
    AVFilterLink *in = vln_context(raw)->inputs[0];
    AVFrame *f = NULL;
    *status = count ? ff_inlink_consume_samples(in, count, count, &f) : ff_inlink_consume_frame(in, &f);
    *frame = (uintptr_t)f;
    *writable = f && av_frame_is_writable(f);
    *samples = f ? f->nb_samples : 0;
    *pts = f ? f->pts : AV_NOPTS_VALUE;
    return true;
}
bool vln_acknowledge(uint64_t raw, uint64_t *present, uint64_t *status, uint64_t *pts)
{
    int code = 0;
    int64_t timestamp = AV_NOPTS_VALUE;
    *present = ff_inlink_acknowledge_status(vln_context(raw)->inputs[0], &code, &timestamp);
    *status = code;
    *pts = timestamp;
    return true;
}
bool vln_output_status(uint64_t raw, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(vln_context(raw)->outputs[0], status, pts);
    return true;
}
bool vln_wanted(uint64_t raw, uint64_t *wanted)
{
    *wanted = ff_outlink_frame_wanted(vln_context(raw)->outputs[0]);
    return true;
}
bool vln_request(uint64_t raw)
{
    ff_inlink_request_frame(vln_context(raw)->inputs[0]);
    return true;
}
typedef struct {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **inputs, **outputs;
} VLoudFormats;
bool vln_formats(uint64_t raw, uint64_t *status)
{
    VLoudFormats *job = (VLoudFormats *)(uintptr_t)raw;
    static const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_DBL, AV_SAMPLE_FMT_NONE };
    *status = ff_set_sample_formats_from_list2(job->ctx, job->inputs, job->outputs, formats);
    return true;
}
bool vln_rate(uint64_t raw, uint64_t *status)
{
    VLoudFormats *job = (VLoudFormats *)(uintptr_t)raw;
    static const int rates[] = { 192000, -1 };
    *status = ff_set_common_samplerates_from_list2(job->ctx, job->inputs, job->outputs, rates);
    return true;
}
static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    LoudNormContext *s = ctx->priv;
    VLoudFormats job = { ctx, in, out };
    uint64_t code;
    return vive_loudnorm_formats((uintptr_t)&job, s->state, sizeof(s->state), &code) ? (int)(int64_t)code : AVERROR_BUG;
}
static av_cold int init(AVFilterContext *ctx)
{
    LoudNormContext *s = ctx->priv;
    uint64_t code;
    bool ok = vive_loudnorm_init((uintptr_t)ctx, s->state, sizeof(s->state),
        av_double2int(s->target_i), av_double2int(s->target_lra), av_double2int(s->target_tp),
        av_double2int(s->measured_i), av_double2int(s->measured_lra), av_double2int(s->measured_tp),
        av_double2int(s->measured_thresh), av_double2int(s->offset), s->linear, s->stats_file_str != NULL,
        s->print_format, AVERROR(EINVAL), &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static int config_input(AVFilterLink *in)
{
    AVFilterContext *ctx = in->dst;
    LoudNormContext *s = ctx->priv;
    uint64_t code;
    bool ok = vive_loudnorm_config((uintptr_t)ctx, s->state, sizeof(s->state), s->gains, sizeof(s->gains),
        s->peak, sizeof(s->peak), in->ch_layout.nb_channels, in->sample_rate, s->dual_mono, AVERROR(ENOMEM), &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    LoudNormContext *s = ctx->priv;
    uint64_t code;
    bool ok = vive_loudnorm_activate((uintptr_t)ctx, s->state, sizeof(s->state), s->gains, sizeof(s->gains),
                                     s->pts, sizeof(s->pts), AVERROR(ENOMEM), FFERROR_NOT_READY, &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx)
{
    LoudNormContext *s = ctx->priv;
    vive_loudnorm_uninit((uintptr_t)ctx, s->state, sizeof(s->state), s->meter[0] && s->meter[1], s->print_format);
}
