/* SPDX-License-Identifier: BSD-3-Clause. Copyright (C) 2010 Chris Moeller. See LICENSE.upstream. */
#include "hdcd.h"
static AVFilterContext *vhd_ctx(uint64_t ctx) { return (AVFilterContext *)(uintptr_t)ctx; }
static AVFrame *vhd_frame(uint64_t value) { return (AVFrame *)(uintptr_t)value; }
static bool vhd_result(int ret, uint64_t *why)
{
    if (ret < 0)
        *why = (uint64_t)(int64_t)ret;
    return ret >= 0;
}
#include "log.h"

typedef struct {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
} VHDQuery;

bool vhd_layouts(uint64_t query, uint64_t *why)
{
    VHDQuery *q = (VHDQuery *)(uintptr_t)query;
    static const AVChannelLayout layouts[] = { AV_CHANNEL_LAYOUT_MONO, AV_CHANNEL_LAYOUT_STEREO, {0} };
    return vhd_result(ff_set_common_channel_layouts_from_list2(q->ctx, q->in, q->out, layouts), why);
}

bool vhd_formats(uint64_t query, uint64_t output, uint64_t first, uint64_t second, uint64_t third, uint64_t fourth, uint64_t count, uint64_t *why)
{
    static const enum AVSampleFormat types[] = { AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_S16P, AV_SAMPLE_FMT_S32, AV_SAMPLE_FMT_S32P };
    VHDQuery *q = (VHDQuery *)(uintptr_t)query;
    enum AVSampleFormat list[] = { types[first], types[second], types[third], types[fourth], AV_SAMPLE_FMT_NONE };
    list[count] = AV_SAMPLE_FMT_NONE;
    return vhd_result(ff_formats_ref(ff_make_sample_format_list(list), &(output ? q->out : q->in)[0]->formats), why);
}

bool vhd_rates(uint64_t query, uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f, uint64_t *why)
{
    VHDQuery *q = (VHDQuery *)(uintptr_t)query;
    int rates[] = { a, b, c, d, e, f, -1 };
    return vhd_result(ff_set_common_samplerates_from_list2(q->ctx, q->in, q->out, rates), why);
}

bool vhd_alloc(uint64_t ctx, uint64_t count, uint64_t *raw, uint64_t *why)
{
    AVFrame *out = ff_get_audio_buffer(vhd_ctx(ctx)->outputs[0], count);
    *raw = (uintptr_t)out;
    return vhd_result(out ? 0 : AVERROR(ENOMEM), why);
}

bool vhd_properties(uint64_t ctx, uint64_t input, uint64_t output, uint64_t *why)
{
    AVFrame *out = vhd_frame(output);
    int ret = av_frame_copy_props(out, vhd_frame(input));
    if (ret >= 0)
        out->format = vhd_ctx(ctx)->outputs[0]->format;
    return vhd_result(ret, why);
}

bool vhd_unpack_plane(uint64_t input, uint64_t output, uint64_t plane, uint64_t count, uint64_t width, uint64_t bits, uint64_t start, uint64_t stride)
{
    AVFrame *out = vhd_frame(output);
    size_t bytes = (size_t)out->nb_samples * out->ch_layout.nb_channels * sizeof(int32_t);
    return vive_hdcd_unpack(vhd_frame(input)->extended_data[plane], count * width, out->data[0], bytes,
                            count, width, bits, start, stride, HAVE_BIGENDIAN);
}

bool vhd_decode(uint64_t ctx, uint64_t output, uint64_t count, uint64_t channels, uint64_t bits, uint64_t mode, uint64_t force, uint64_t paired)
{
    HDCDContext *s = vhd_ctx(ctx)->priv;
    return vive_hdcd_process(ctx, s->decoder, sizeof(s->decoder), vhd_frame(output)->data[0],
                             count * channels * sizeof(int32_t), count, channels, bits, mode, force, paired, HAVE_BIGENDIAN);
}

bool vhd_free(uint64_t raw)
{
    AVFrame *f = vhd_frame(raw);
    av_frame_free(&f);
    return true;
}

bool vhd_send(uint64_t ctx, uint64_t raw, uint64_t *why)
{
    *why = (uint64_t)(int64_t)ff_filter_frame(vhd_ctx(ctx)->outputs[0], vhd_frame(raw));
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    HDCDContext *s = ctx->priv;
    return vive_hdcd_init((uintptr_t)ctx, s->decoder, sizeof(s->decoder), s->disable_autoconvert) ? 0 : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    HDCDContext *s = ctx->priv;
    vive_hdcd_summary((uintptr_t)ctx, s->decoder, sizeof(s->decoder));
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    VHDQuery q = { ctx, in, out };
    uint64_t status;
    return vive_hdcd_query((uintptr_t)&q, &status) ? (int)(int64_t)status : AVERROR_BUG;
}

static int config_input(AVFilterLink *link)
{
    AVFilterContext *ctx = link->dst;
    HDCDContext *s = ctx->priv;
    uint64_t bits, stereo;
    if (!vive_hdcd_config((uintptr_t)ctx, s->decoder, sizeof(s->decoder), av_get_bytes_per_sample(link->format),
                          link->ch_layout.nb_channels, link->sample_rate, s->bits_per_sample, s->process_stereo, s->cdt_ms, &bits, &stereo))
        return AVERROR_BUG;
    s->bits_per_sample = bits;
    s->process_stereo = stereo;
    return 0;
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    AVFilterContext *ctx = link->dst;
    HDCDContext *s = ctx->priv;
    uint64_t status;
    return vive_hdcd_frame((uintptr_t)ctx, (uintptr_t)in, in->nb_samples, in->ch_layout.nb_channels,
                           av_get_bytes_per_sample(link->format), av_sample_fmt_is_planar(link->format),
                           s->bits_per_sample, s->analyze_mode, s->force_pe, s->process_stereo, &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}
