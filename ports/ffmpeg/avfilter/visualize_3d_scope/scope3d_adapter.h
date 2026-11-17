/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg a3dscope, Copyright (c) 2022 Paul B Mahol. */
#include "scope3d.h"
#include "picture_plane.h"

static int filter_frame(AVFilterLink *inlink, AVFrame *input);
#define VIVE_PICTURE_TAG a3dscope
#define VIVE_PICTURE_DRAW filter_frame
#include "picture_flow.h"

typedef struct {
    AVFilterContext *ctx;
    AVFrame *out;
    VPicturePlane rgba;
    float matrices[7][16];
} V3DPicture;
static V3DPicture *v3d(uint64_t raw) { return (V3DPicture *)(uintptr_t)raw; }
static Audio3dScopeContext *v3d_state(uint64_t raw) { return v3d(raw)->ctx->priv; }

bool v3d_allocate(uint64_t job)
{
    V3DPicture *p = v3d(job);
    AVFilterLink *out = p->ctx->outputs[0];
    p->out = ff_get_video_buffer(out, out->w, out->h);
    if (!p->out) return false;
    p->rgba = vpic_plane(p->out, 0, (size_t)out->w * 4, out->h);
    return true;
}
bool v3d_context(uint64_t job, uint64_t *ctx) { *ctx = (uintptr_t)v3d(job)->ctx; return true; }
bool v3d_keep(uint64_t job, uint64_t frame) { v3d_state(job)->frames[0] = (AVFrame *)(uintptr_t)frame; return true; }
bool v3d_metadata(uint64_t job, uint64_t input)
{
    V3DPicture *p = v3d(job);
    const AVFrame *in = (const AVFrame *)(uintptr_t)input;
    p->out->pts = av_rescale_q(in->pts, p->ctx->inputs[0]->time_base, p->ctx->outputs[0]->time_base);
    p->out->sample_aspect_ratio = (AVRational){ 1, 1 };
    p->out->duration = 1;
    return true;
}
bool v3d_clear(uint64_t job)
{
    V3DPicture *p = v3d(job);
    return vive_a3dscope_clear(p->rgba.base, p->rgba.bytes, p->out->width, p->out->height,
                               p->rgba.origin, p->rgba.stride);
}
bool v3d_camera(uint64_t job)
{
    V3DPicture *p = v3d(job);
    const Audio3dScopeContext *s = p->ctx->priv;
    const float options[] = { s->fov, s->roll, s->pitch, s->yaw, s->zoom[0], s->zoom[1], s->zoom[2],
                              s->eye[0], s->eye[1], s->eye[2] };
    return vive_a3dscope_camera((const uint8_t *)options, sizeof(options),
                                (uint8_t *)p->matrices, sizeof(p->matrices), s->w, s->h, HAVE_BIGENDIAN);
}
bool v3d_channels(uint64_t job, uint64_t age, uint64_t *channels)
{
    const AVFrame *f = v3d_state(job)->frames[age];
    *channels = f ? f->ch_layout.nb_channels : 0;
    return true;
}
bool v3d_plot(uint64_t job, uint64_t age, uint64_t channel)
{
    V3DPicture *p = v3d(job);
    const Audio3dScopeContext *s = p->ctx->priv;
    const AVFrame *f = s->frames[age];
    return vive_a3dscope_plot(f->extended_data[channel], (size_t)f->nb_samples * sizeof(float),
                              (const uint8_t *)p->matrices[6], sizeof(p->matrices[6]), p->rgba.base, p->rgba.bytes,
                              s->w, s->h, p->rgba.origin, p->rgba.stride, channel, f->ch_layout.nb_channels,
                              s->nb_samples, age, HAVE_BIGENDIAN);
}
bool v3d_free_slot(uint64_t ctx, uint64_t i)
{
    Audio3dScopeContext *s = vpic_context(ctx)->priv;
    av_frame_free(&s->frames[i]);
    return true;
}
bool v3d_move_slot(uint64_t ctx, uint64_t from, uint64_t to)
{
    Audio3dScopeContext *s = vpic_context(ctx)->priv;
    s->frames[to] = s->frames[from]; s->frames[from] = NULL;
    return true;
}
bool v3d_release_raw(uint64_t raw) { AVFrame *f = (AVFrame *)(uintptr_t)raw; av_frame_free(&f); return true; }
bool v3d_release_output(uint64_t job) { av_frame_free(&v3d(job)->out); return true; }
bool v3d_deliver(uint64_t job, uint64_t *code)
{
    V3DPicture *p = v3d(job);
    *code = ff_filter_frame(p->ctx->outputs[0], p->out);
    return true;
}
static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    V3DPicture p = { .ctx = in->dst };
    Audio3dScopeContext *s = p.ctx->priv;
    uint64_t rc;
    return vive_a3dscope_picture((uintptr_t)&p, (uintptr_t)frame, s->size, AVERROR(ENOMEM), &rc) ? (int)rc : AVERROR_BUG;
}
static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    static const enum AVSampleFormat samples[] = { AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_NONE };
    static const enum AVPixelFormat pixels[] = { AV_PIX_FMT_RGBA, AV_PIX_FMT_NONE };
    VPictureFormats f = { in, out, samples, pixels };
    uint64_t rc;
    return vive_a3dscope_formats((uintptr_t)&f, &rc) ? (int)rc : AVERROR_BUG;
}
static int config_input(AVFilterLink *in)
{
    Audio3dScopeContext *s = in->dst->priv;
    uint64_t samples;
    if (!vive_a3dscope_hop(in->sample_rate, s->frame_rate.num, s->frame_rate.den, &samples)) return AVERROR_BUG;
    s->nb_samples = (int)samples;
    return 0;
}
static int config_output(AVFilterLink *out)
{
    const Audio3dScopeContext *s = out->src->priv;
    out->w = s->w; out->h = s->h;
    out->sample_aspect_ratio = (AVRational){ 1, 1 };
    ff_filter_link(out)->frame_rate = s->frame_rate;
    out->time_base = av_inv_q(s->frame_rate);
    return 0;
}
static int activate(AVFilterContext *ctx)
{
    const Audio3dScopeContext *s = ctx->priv;
    uint64_t status;
    return vive_a3dscope_activate((uintptr_t)ctx, s->nb_samples, FFERROR_NOT_READY, &status) ? (int)status : AVERROR_BUG;
}
static void uninit(AVFilterContext *ctx) { vive_a3dscope_close((uintptr_t)ctx); }
