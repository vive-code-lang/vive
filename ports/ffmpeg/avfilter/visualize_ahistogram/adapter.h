/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "visualize_ahistogram.h"

static int filter_frame(AVFilterLink *in, AVFrame *frame);
#define VIVE_PICTURE_TAG ahistogram
#define VIVE_PICTURE_DRAW filter_frame
#include "picture_flow.h"
#include "picture_plane.h"

static AVFilterContext *vhist_ctx(uint64_t h) { return (AVFilterContext *)(uintptr_t)h; }
static AudioHistogramContext *vhist_s(uint64_t h) { return vhist_ctx(h)->priv; }
static AVFrame *vhist_frame(uint64_t h) { return (AVFrame *)(uintptr_t)h; }

bool vhist_input_shape(uint64_t h, uint64_t samples, uint64_t channels)
{
    AudioHistogramContext *s = vhist_s(h);
    s->nb_samples = samples;
    s->dchannels = channels;
    return true;
}
bool vhist_allocate_bins(uint64_t h, uint64_t table, uint64_t bins)
{
    AudioHistogramContext *s = vhist_s(h);
    s->bin_bytes = bins * sizeof(uint64_t);
    s->bins[table] = av_calloc(bins, sizeof(uint64_t));
    return s->bins[table] != NULL;
}
bool vhist_picture_shape(uint64_t h, uint64_t top)
{
    AudioHistogramContext *s = vhist_s(h);
    AVFilterLink *out = vhist_ctx(h)->outputs[0];
    out->w = s->w;
    out->h = s->h;
    out->sample_aspect_ratio = (AVRational){1, 1};
    ff_filter_link(out)->frame_rate = s->frame_rate;
    out->time_base = av_inv_q(s->frame_rate);
    s->histogram_h = s->ypos = top;
    return true;
}
bool vhist_allocate_summary(uint64_t h, uint64_t width)
{
    AudioHistogramContext *s = vhist_s(h);
    s->summary = av_malloc_array(width, 3 * sizeof(float));
    return s->summary != NULL;
}
bool vhist_matches(uint64_t h, uint64_t *same)
{
    AVFrame *f = vhist_s(h)->out;
    AVFilterLink *out = vhist_ctx(h)->outputs[0];
    *same = f && f->width == out->w && f->height == out->h;
    return true;
}
bool vhist_allocate_picture(uint64_t h)
{
    AudioHistogramContext *s = vhist_s(h);
    AVFilterLink *out = vhist_ctx(h)->outputs[0];
    av_frame_free(&s->out);
    s->out = ff_get_video_buffer(out, out->w, out->h);
    return s->out != NULL;
}
bool vhist_writable(uint64_t h, uint64_t *status)
{
    *status = ff_inlink_make_frame_writable(vhist_ctx(h)->outputs[0], &vhist_s(h)->out);
    return true;
}
bool vhist_lookup(uint64_t h, uint64_t slot, uint64_t *frame)
{
    *frame = (uintptr_t)vhist_s(h)->in[slot];
    return true;
}
bool vhist_plane(uint64_t h, uint64_t raw, uint64_t channel, uint64_t table, uint64_t base, uint64_t count)
{
    AudioHistogramContext *s = vhist_s(h);
    return vive_ahist_add(vhist_frame(raw)->extended_data[channel], count * sizeof(float),
                          s->bins[table], s->bin_bytes, base, s->w, s->ascale, s->hmode, HAVE_BIGENDIAN);
}
bool vhist_stamp(uint64_t h, uint64_t raw)
{
    AVFilterContext *ctx = vhist_ctx(h);
    AVFrame *out = vhist_s(h)->out;
    out->pts = av_rescale_q(vhist_frame(raw)->pts, ctx->inputs[0]->time_base, ctx->outputs[0]->time_base);
    out->duration = 1;
    return true;
}
bool vhist_keep(uint64_t h, uint64_t slot, uint64_t raw, uint64_t next)
{
    AudioHistogramContext *s = vhist_s(h);
    av_frame_free(&s->in[slot]);
    s->in[slot] = vhist_frame(raw);
    s->frame_count = next;
    return true;
}
bool vhist_paint(uint64_t h, uint64_t fresh)
{
    AudioHistogramContext *s = vhist_s(h);
    AVFrame *p = s->out;
    VPicturePlane planes[4];
    for (unsigned i = 0; i < 4; i++)
        planes[i] = vpic_plane(p, i, p->width, p->height);
    uint64_t largest, next;
    if (!vive_ahist_max(s->bins[0], s->bin_bytes, s->bins[1], s->bin_bytes, &largest) ||
        !vive_ahist_paint(s->bins[0], s->bin_bytes, s->bins[1], s->bin_bytes,
                          s->summary, s->summary ? (size_t)s->w * 3 * sizeof(float) : 0,
                          planes[0].base, planes[0].bytes, planes[1].base, planes[1].bytes,
                          planes[2].base, planes[2].bytes, planes[3].base, planes[3].bytes,
                          p->linesize[0], p->linesize[1], p->linesize[2], p->linesize[3],
                          s->w, s->h, s->histogram_h, s->ypos, s->dchannels, s->dmode,
                          s->scale, s->slide, fresh, largest, &next))
        return false;
    s->ypos = next;
    return true;
}
bool vhist_clone(uint64_t h, uint64_t *raw)
{
    *raw = (uintptr_t)av_frame_clone(vhist_s(h)->out);
    return *raw != 0;
}
bool vhist_submit(uint64_t h, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(vhist_ctx(h)->outputs[0], vhist_frame(raw));
    return true;
}
bool vhist_release(uint64_t raw)
{
    AVFrame *f = vhist_frame(raw);
    av_frame_free(&f);
    return true;
}
bool vhist_free_storage(uint64_t h)
{
    AudioHistogramContext *s = vhist_s(h);
    av_frame_free(&s->out);
    av_freep(&s->bins[0]);
    av_freep(&s->bins[1]);
    av_freep(&s->summary);
    return true;
}
bool vhist_free_slot(uint64_t h, uint64_t slot)
{
    av_frame_free(&vhist_s(h)->in[slot]);
    return true;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    static const enum AVSampleFormat audio[] = { AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_NONE };
    static const enum AVPixelFormat video[] = { AV_PIX_FMT_YUVA444P, AV_PIX_FMT_NONE };
    VPictureFormats f = { in, out, audio, video };
    uint64_t code;
    return vive_ahistogram_formats((uintptr_t)&f, &code) ? (int)code : AVERROR_BUG;
}
static int config_input(AVFilterLink *link)
{
    AudioHistogramContext *s = link->dst->priv;
    uint64_t code;
    return vive_ahist_input((uintptr_t)link->dst, s->w, link->ch_layout.nb_channels, s->dmode,
                            link->sample_rate, s->frame_rate.num, s->frame_rate.den,
                            AVERROR(ENOMEM), &code) ? (int)code : AVERROR_BUG;
}
static int config_output(AVFilterLink *link)
{
    AudioHistogramContext *s = link->src->priv;
    uint64_t code;
    return vive_ahist_output((uintptr_t)link->src, s->w, s->h, av_float2int(s->phisto), s->dmode,
                             AVERROR(ENOMEM), &code) ? (int)code : AVERROR_BUG;
}
static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    AudioHistogramContext *s = link->dst->priv;
    uint64_t code;
    return vive_ahist_frame((uintptr_t)link->dst, (uintptr_t)in, in->nb_samples, link->ch_layout.nb_channels,
                            s->w, s->dmode, (int64_t)s->count, s->frame_count,
                            AVERROR(ENOMEM), &code) ? (int)code : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    AudioHistogramContext *s = ctx->priv;
    uint64_t code;
    return vive_ahistogram_activate((uintptr_t)ctx, s->nb_samples, FFERROR_NOT_READY, &code) ? (int)code : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx)
{
    AudioHistogramContext *s = ctx->priv;
    vive_ahist_uninit((uintptr_t)ctx, FF_ARRAY_ELEMS(s->in));
}
