/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "avectorscope.h"

static AVFilterContext *vvs_context(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AudioVectorScopeContext *vvs_state(uint64_t raw) { return vvs_context(raw)->priv; }
static AVFrame *vvs_frame(uint64_t handle) { return (AVFrame *)(uintptr_t)handle; }
static size_t vvs_picture_size(const AVFrame *p)
{
    return (size_t)(p->height - 1) * p->linesize[0] + (size_t)p->width * 4;
}

typedef struct {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
} VVSFormats;
bool vvs_input_formats(uint64_t job, uint64_t *code)
{
    VVSFormats *f = (VVSFormats *)(uintptr_t)job;
    static const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_NONE };
    *code = ff_formats_ref(ff_make_sample_format_list(formats),&f->in[0]->formats);
    return true;
}
bool vvs_stereo(uint64_t job, uint64_t *code)
{
    VVSFormats *f = (VVSFormats *)(uintptr_t)job;
    static const AVChannelLayout layouts[] = {AV_CHANNEL_LAYOUT_STEREO, { .nb_channels = 0 }};
    *code = ff_set_common_channel_layouts_from_list2(f->ctx,f->in,f->out,layouts);
    return true;
}
bool vvs_output_formats(uint64_t job, uint64_t *code)
{
    VVSFormats *f = (VVSFormats *)(uintptr_t)job;
    static const enum AVPixelFormat formats[] = { AV_PIX_FMT_RGBA, AV_PIX_FMT_NONE };
    *code = ff_formats_ref(ff_make_pixel_format_list(formats),&f->out[0]->formats);
    return true;
}
bool vvs_backward(uint64_t raw, uint64_t *status) { *status = ff_outlink_get_status(vvs_context(raw)->outputs[0]); return true; }
bool vvs_stop(uint64_t raw, uint64_t status) { ff_inlink_set_status(vvs_context(raw)->inputs[0], status); return true; }
bool vvs_consume(uint64_t raw, uint64_t samples, uint64_t *handle, uint64_t *status)
{
    AVFrame *in = NULL;
    *status = ff_inlink_consume_samples(vvs_context(raw)->inputs[0], samples, samples, &in);
    *handle = (uintptr_t)in;
    return true;
}
bool vvs_queued(uint64_t raw, uint64_t *samples) { *samples = ff_inlink_queued_samples(vvs_context(raw)->inputs[0]); return true; }
bool vvs_ready(uint64_t raw, uint64_t priority) { ff_filter_set_ready(vvs_context(raw), priority); return true; }
bool vvs_forward_status(uint64_t raw, uint64_t *done)
{
    AVFilterContext *ctx = vvs_context(raw);
    int status;
    int64_t pts;
    *done = ff_inlink_acknowledge_status(ctx->inputs[0], &status, &pts);
    if (*done) ff_outlink_set_status(ctx->outputs[0], status, pts);
    return true;
}
bool vvs_wanted(uint64_t raw, uint64_t *yes) { *yes = ff_outlink_frame_wanted(vvs_context(raw)->outputs[0]); return true; }
bool vvs_request(uint64_t raw) { ff_inlink_request_frame(vvs_context(raw)->inputs[0]); return true; }

bool vvs_fits(uint64_t raw, uint64_t *fits)
{
    AVFrame *p = vvs_state(raw)->outpicref;
    AVFilterLink *out = vvs_context(raw)->outputs[0];
    *fits = p && p->width == out->w && p->height == out->h;
    return true;
}
bool vvs_allocate(uint64_t raw)
{
    AudioVectorScopeContext *s = vvs_state(raw);
    AVFilterLink *out = vvs_context(raw)->outputs[0];
    av_frame_free(&s->outpicref);
    s->outpicref = ff_get_video_buffer(out,out->w,out->h);
    if (!s->outpicref) return false;
    s->outpicref->sample_aspect_ratio = (AVRational){1,1};
    return true;
}
bool vvs_clear(uint64_t raw)
{
    AVFrame *p = vvs_state(raw)->outpicref;
    return vive_vector_clear(p->data[0],vvs_picture_size(p),p->linesize[0],p->width,p->height);
}
bool vvs_clock(uint64_t raw, uint64_t source)
{
    AVFilterContext *ctx = vvs_context(raw);
    AVFrame *p = vvs_state(raw)->outpicref;
    p->pts = av_rescale_q(vvs_frame(source)->pts,ctx->inputs[0]->time_base,ctx->outputs[0]->time_base);
    p->duration = 1;
    return true;
}
bool vvs_writable(uint64_t raw, uint64_t *status)
{
    *status = ff_inlink_make_frame_writable(vvs_context(raw)->outputs[0], &vvs_state(raw)->outpicref);
    return true;
}
static uint32_t vvs_rgba(const int *v)
{
    return (uint32_t)v[0] | (uint32_t)v[1]<<8 | (uint32_t)v[2]<<16 | (uint32_t)v[3]<<24;
}
bool vvs_fade_rows(uint64_t raw, uint64_t first, uint64_t rows)
{
    AudioVectorScopeContext *s = vvs_state(raw);
    AVFrame *p = s->outpicref;
    return vive_vector_fade(p->data[0]+first*p->linesize[0],(rows-1)*p->linesize[0]+(size_t)p->width*4,
                            p->linesize[0],p->width,rows,vvs_rgba(s->fade));
}
static int vvs_fade_job(AVFilterContext *ctx, void *unused, int index, int jobs)
{
    return vive_vector_job((uintptr_t)ctx,ctx->outputs[0]->h,index,jobs) ? 0 : AVERROR_BUG;
}
bool vvs_run_fade(uint64_t raw, uint64_t jobs)
{
    return ff_filter_execute(vvs_context(raw),vvs_fade_job,NULL,NULL,jobs) >= 0;
}
bool vvs_render(uint64_t raw, uint64_t input)
{
    AudioVectorScopeContext *s = vvs_state(raw);
    AVFrame *in = vvs_frame(input), *p = s->outpicref;
    int bytes = av_get_bytes_per_sample(in->format);
    return vive_vector_project(in->data[0],(size_t)in->nb_samples*2*bytes,p->data[0],vvs_picture_size(p),
                               s->state,sizeof(s->state),p->linesize[0],p->width,p->height,bytes,s->mode,s->scale,
                               s->swap,s->mirror,av_double2int(s->zoom),s->draw,vvs_rgba(s->contrast),HAVE_BIGENDIAN);
}
bool vvs_clone(uint64_t raw, uint64_t *copy) { *copy=(uintptr_t)av_frame_clone(vvs_state(raw)->outpicref); return *copy!=0; }
bool vvs_release(uint64_t handle) { AVFrame *p=vvs_frame(handle); av_frame_free(&p); return true; }
bool vvs_submit(uint64_t raw, uint64_t frame, uint64_t *status) { *status=ff_filter_frame(vvs_context(raw)->outputs[0],vvs_frame(frame)); return true; }

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    VVSFormats job = {ctx,in,out};
    uint64_t code;
    return vive_vector_formats((uintptr_t)&job,&code) ? (int)code : AVERROR_BUG;
}
static int config_input(AVFilterLink *in)
{
    AudioVectorScopeContext *s = in->dst->priv;
    uint64_t samples;
    if (!vive_vector_hop(in->sample_rate,s->frame_rate.num,s->frame_rate.den,&samples))
        return AVERROR_BUG;
    s->nb_samples = samples;
    return 0;
}
static int config_output(AVFilterLink *out)
{
    AudioVectorScopeContext *s=out->src->priv;
    out->w=s->w;
    out->h=s->h;
    out->time_base=av_inv_q(s->frame_rate);
    ff_filter_link(out)->frame_rate=s->frame_rate;
    out->sample_aspect_ratio=(AVRational){1,1};
    return vive_vector_geometry(s->state,sizeof(s->state),s->w,s->h,s->mode) ? 0 : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    AudioVectorScopeContext *s = ctx->priv;
    uint64_t code;
    return vive_vector_activate((uintptr_t)ctx,s->nb_samples,s->h,ff_filter_get_nb_threads(ctx),AVERROR(ENOMEM),
                                FFERROR_NOT_READY,&code) ? (int)code : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx) { AudioVectorScopeContext *s=ctx->priv; av_frame_free(&s->outpicref); }
