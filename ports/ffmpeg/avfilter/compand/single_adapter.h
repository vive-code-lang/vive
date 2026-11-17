/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "vive_compand.h"

static AVFilterContext *vcp_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AVFrame *vcp_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vcp_reset(uint64_t raw)
{
    CompandContext *s = vcp_ctx(raw)->priv;
    av_freep(&s->channels);
    av_freep(&s->nodes);
    av_frame_free(&s->delay_frame);
    return true;
}
bool vcp_tables(uint64_t raw, uint64_t channels, uint64_t node_bytes)
{
    CompandContext *s = vcp_ctx(raw)->priv;
    s->channels = av_calloc(channels, 24);
    s->nodes = av_mallocz(node_bytes);
    s->node_bytes = node_bytes;
    return s->channels && s->nodes;
}
bool vcp_delay_buffer(uint64_t raw, uint64_t samples)
{
    AVFilterContext *ctx = vcp_ctx(raw);
    CompandContext *s = ctx->priv;
    s->delay_frame = ff_get_audio_buffer(ctx->outputs[0], samples);
    return s->delay_frame != NULL;
}
bool vcp_with_tables(uint64_t raw, uint64_t *code)
{
    AVFilterContext *ctx = vcp_ctx(raw);
    AVFilterLink *out = ctx->outputs[0];
    CompandContext *s = ctx->priv;
    size_t channels = out->ch_layout.nb_channels;
    return vive_compand_settings(raw, (const uint8_t *)s->attacks, strlen(s->attacks),
        (const uint8_t *)s->decays, strlen(s->decays), (const uint8_t *)s->points, strlen(s->points),
        s->channels, channels * 24, s->nodes, s->node_bytes, channels, out->sample_rate,
        av_double2int(s->curve_dB), av_double2int(s->gain_dB), av_double2int(s->initial_volume),
        av_double2int(s->delay), AVERROR(EINVAL), AVERROR(ENOMEM), &s->min_in, &s->min_out,
        &s->delay_samples, code);
}
bool vcp_report(uint64_t raw, uint64_t message, uint64_t a, uint64_t b)
{
    AVFilterContext *ctx = vcp_ctx(raw);
    switch (message) {
    case 0: av_log(ctx, AV_LOG_ERROR, "Invalid number of channels: %d\n", (int)a); break;
    case 1: av_log(ctx, AV_LOG_WARNING,
                   "Number of attacks/decays bigger than number of channels. Ignoring rest of entries.\n"); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "Number of attacks %d differs from number of decays %d.\n",
                   (int)a, (int)b); break;
    }
    return true;
}
bool vcp_frame_alloc(uint64_t raw, uint64_t n, uint64_t *frame)
{
    AVFrame *f = ff_get_audio_buffer(vcp_ctx(raw)->outputs[0], n);
    *frame = (uintptr_t)f;
    return f != NULL;
}
bool vcp_properties(uint64_t input, uint64_t output, uint64_t *code)
{
    *code = av_frame_copy_props(vcp_frame(output), vcp_frame(input));
    return true;
}
bool vcp_process(uint64_t raw, uint64_t input, uint64_t output, uint64_t ch, uint64_t skip, uint64_t pos)
{
    CompandContext *s = vcp_ctx(raw)->priv;
    AVFrame *in = vcp_frame(input), *out = vcp_frame(output);
    size_t source_size = in == out ? 0 : in->nb_samples * sizeof(double);
    return vive_compand_row(in == out ? NULL : in->extended_data[ch], source_size,
                            out ? out->extended_data[ch] : NULL, out ? out->nb_samples * sizeof(double) : 0,
                            s->delay_frame ? s->delay_frame->extended_data[ch] : NULL,
                            s->delay_samples * sizeof(double), s->channels + ch * 24, 24,
                            s->nodes, s->node_bytes, s->min_in, s->min_out, skip, pos, HAVE_BIGENDIAN);
}
bool vcp_drain_channel(uint64_t raw, uint64_t output, uint64_t ch, uint64_t pos)
{
    CompandContext *s = vcp_ctx(raw)->priv;
    AVFrame *out = vcp_frame(output);
    return vive_compand_drain_row(s->delay_frame->extended_data[ch], s->delay_samples * sizeof(double),
        out->extended_data[ch], out->nb_samples * sizeof(double), s->nodes, s->node_bytes,
        s->channels + ch * 24, 24, s->min_in, s->min_out, pos, HAVE_BIGENDIAN);
}
bool vcp_stamp(uint64_t raw, uint64_t pts) { vcp_frame(raw)->pts = pts; return true; }
bool vcp_release(uint64_t raw)
{
    AVFrame *f = vcp_frame(raw);
    av_frame_free(&f);
    return true;
}
bool vcp_send(uint64_t raw, uint64_t output, uint64_t *code)
{
    *code = ff_filter_frame(vcp_ctx(raw)->outputs[0], vcp_frame(output));
    return true;
}
bool vcp_request(uint64_t raw, uint64_t *code)
{
    *code = ff_request_frame(vcp_ctx(raw)->inputs[0]);
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    CompandContext *s = ctx->priv;
    return vive_compand_init(s->timing, sizeof(s->timing), AV_NOPTS_VALUE) ? 0 : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx) { vive_compand_uninit((uintptr_t)ctx); }
static int config_output(AVFilterLink *out)
{
    AVFilterContext *ctx = out->src;
    CompandContext *s = ctx->priv;
    uint64_t code;
    bool ok = vive_compand_config((uintptr_t)ctx, (const uint8_t *)s->points, strlen(s->points),
                                  out->ch_layout.nb_channels, AVERROR(EINVAL), AVERROR(ENOMEM), &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    AVFilterContext *ctx = in->dst;
    CompandContext *s = ctx->priv;
    uint64_t code;
    bool ok = vive_compand_frame((uintptr_t)ctx, s->timing, sizeof(s->timing), (uintptr_t)frame,
        av_frame_is_writable(frame), frame->nb_samples, in->ch_layout.nb_channels, in->sample_rate,
        frame->pts, in->time_base.num, in->time_base.den, s->delay_samples, AV_NOPTS_VALUE, AVERROR(ENOMEM), &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static int request_frame(AVFilterLink *out)
{
    AVFilterContext *ctx = out->src;
    CompandContext *s = ctx->priv;
    uint64_t code;
    bool ok = vive_compand_request((uintptr_t)ctx, s->timing, sizeof(s->timing), out->ch_layout.nb_channels,
        out->sample_rate, out->time_base.num, out->time_base.den, ctx->is_disabled, s->delay_samples,
        AVERROR_EOF, AVERROR(ENOMEM), &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
