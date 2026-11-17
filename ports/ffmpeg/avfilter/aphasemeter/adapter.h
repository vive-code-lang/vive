/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "aphasemeter.h"

static AVFilterContext *vph_ctx(uint64_t x) { return (AVFilterContext *)(uintptr_t)x; }
static AudioPhaseMeterContext *vph_s(uint64_t x) { return vph_ctx(x)->priv; }
static AVFrame *vph_frame(uint64_t x) { return (AVFrame *)(uintptr_t)x; }
static size_t vph_bytes(const AVFrame *p) { return (size_t)(p->height-1)*p->linesize[0]+(size_t)p->width*4; }
static int config_video_output(AVFilterLink *out);
bool vph_add_pad(uint64_t x,uint64_t video,uint64_t *code)
{
    AVFilterPad pad={ .name=video?"out1":"out0",.type=video?AVMEDIA_TYPE_VIDEO:AVMEDIA_TYPE_AUDIO,
                      .config_props=video?config_video_output:NULL };
    *code=ff_append_outpad(vph_ctx(x),&pad); return true;
}
typedef struct { const AVFilterContext *ctx; AVFilterFormatsConfig **in, **out; } VPHFormats;
bool vph_audio_formats(uint64_t x,uint64_t *code)
{
    VPHFormats *f=(VPHFormats *)(uintptr_t)x;
    static const enum AVSampleFormat valid[]={AV_SAMPLE_FMT_FLT,AV_SAMPLE_FMT_NONE};
    AVFilterFormats *formats=ff_make_sample_format_list(valid);
    int ret=ff_formats_ref(formats,&f->in[0]->formats);
    *code=ret<0 ? ret:ff_formats_ref(formats,&f->out[0]->formats); return true;
}
bool vph_stereo(uint64_t x,uint64_t *code)
{
    VPHFormats *f=(VPHFormats *)(uintptr_t)x;
    static const AVChannelLayout valid[]={AV_CHANNEL_LAYOUT_STEREO,{.nb_channels=0}};
    *code=ff_set_common_channel_layouts_from_list2(f->ctx,f->in,f->out,valid); return true;
}
bool vph_video_formats(uint64_t x,uint64_t *code)
{
    VPHFormats *f=(VPHFormats *)(uintptr_t)x;
    static const enum AVPixelFormat valid[]={AV_PIX_FMT_RGBA,AV_PIX_FMT_NONE};
    *code=ff_formats_ref(ff_make_pixel_format_list(valid),&f->out[1]->formats); return true;
}
bool vph_configure_input(uint64_t x,uint64_t duration,uint64_t hop)
{ vph_s(x)->duration=duration; vph_s(x)->nb_samples=hop; return true; }
bool vph_video_link(uint64_t x)
{
    AudioPhaseMeterContext *s=vph_s(x); AVFilterLink *out=vph_ctx(x)->outputs[1];
    out->w=s->w; out->h=s->h; ff_filter_link(out)->frame_rate=s->frame_rate;
    out->time_base=av_inv_q(s->frame_rate); out->sample_aspect_ratio=(AVRational){1,1}; return true;
}
bool vph_parse_color(uint64_t x,uint64_t *code)
{ AudioPhaseMeterContext *s=vph_s(x); *code=av_parse_color(s->mpc,(const char *)s->mpc_str,-1,vph_ctx(x)); return true; }
bool vph_median_state(uint64_t x,uint64_t active) { vph_s(x)->draw_median_phase=active; return true; }
bool vph_backward(uint64_t x,uint64_t pad,uint64_t *status) { *status=ff_outlink_get_status(vph_ctx(x)->outputs[pad]); return true; }
bool vph_stop(uint64_t x,uint64_t status) { ff_inlink_set_status(vph_ctx(x)->inputs[0],status); return true; }
bool vph_consume_count(uint64_t x,uint64_t n,uint64_t *handle,uint64_t *status)
{ AVFrame *f=NULL; *status=ff_inlink_consume_samples(vph_ctx(x)->inputs[0],n,n,&f); *handle=(uintptr_t)f; return true; }
bool vph_consume_frame(uint64_t x,uint64_t *handle,uint64_t *status)
{ AVFrame *f=NULL; *status=ff_inlink_consume_frame(vph_ctx(x)->inputs[0],&f); *handle=(uintptr_t)f; return true; }
bool vph_finished(uint64_t x,uint64_t outputs,uint64_t *closed)
{
    AVFilterContext *ctx=vph_ctx(x); int ret; int64_t pts;
    *closed=ff_inlink_acknowledge_status(ctx->inputs[0],&ret,&pts);
    if (*closed) for (int i=0;i<outputs;i++) ff_outlink_set_status(ctx->outputs[i],ret,pts);
    return true;
}
bool vph_wanted(uint64_t x,uint64_t pad,uint64_t *yes) { *yes=ff_outlink_frame_wanted(vph_ctx(x)->outputs[pad]); return true; }
bool vph_request(uint64_t x) { ff_inlink_request_frame(vph_ctx(x)->inputs[0]); return true; }
bool vph_fits(uint64_t x,uint64_t *same)
{ AVFrame *p=vph_s(x)->out; AVFilterLink *o=vph_ctx(x)->outputs[1]; *same=p && p->width==o->w && p->height==o->h; return true; }
bool vph_allocate(uint64_t x)
{ AudioPhaseMeterContext *s=vph_s(x); AVFilterLink *o=vph_ctx(x)->outputs[1]; av_frame_free(&s->out); s->out=ff_get_video_buffer(o,o->w,o->h); return s->out!=NULL; }
bool vph_writable(uint64_t x,uint64_t *status) { *status=ff_inlink_make_frame_writable(vph_ctx(x)->outputs[1],&vph_s(x)->out); return true; }
bool vph_prepare(uint64_t x,uint64_t fresh)
{ AVFrame *p=vph_s(x)->out; return vive_phase_prepare(p->data[0],vph_bytes(p),p->linesize[0],p->width,p->height,fresh); }
bool vph_measure(uint64_t x,uint64_t handle,uint64_t *mean)
{
    AudioPhaseMeterContext *s=vph_s(x); AVFrame *in=vph_frame(handle),*p=s->out;
    uint32_t rgb=s->contrast[0]|(s->contrast[1]<<8)|(s->contrast[2]<<16);
    return vive_phase_measure(in->data[0],(size_t)in->nb_samples*8,p?p->data[0]:NULL,p?vph_bytes(p):0,
                              p?p->linesize[0]:0,s->w,s->h,s->do_video,s->draw_median_phase,AV_RL32(s->mpc),rgb,HAVE_BIGENDIAN,mean);
}
bool vph_tag(uint64_t handle,uint64_t phase)
{
    char text[128]; snprintf(text,sizeof(text),"%f",(double)av_int2float(phase));
    av_dict_set(&vph_frame(handle)->metadata,"lavfi.aphasemeter.phase",text,0); return true;
}
bool vph_clock(uint64_t x,uint64_t handle,uint64_t *pts,uint64_t *count,uint64_t *rate,uint64_t *num,uint64_t *den)
{
    AVFrame *p=vph_frame(handle); AVRational tb=vph_ctx(x)->inputs[0]->time_base;
    vph_s(x)->time_base=tb; *pts=p->pts; *count=p->nb_samples; *rate=p->sample_rate; *num=tb.num; *den=tb.den; return true;
}
static void vph_interval_tag(uint64_t frame,const char *kind,const char *event,const char *text)
{
    char key[64]; snprintf(key,sizeof(key),"lavfi.aphasemeter.%s_%s",kind,event);
    av_dict_set(&vph_frame(frame)->metadata,key,text,0);
}
bool vph_start(uint64_t x,uint64_t frame,uint64_t which,uint64_t pts)
{
    const char *kind=which?"out_phase":"mono"; const char *text=av_ts2timestr((int64_t)pts,&vph_s(x)->time_base);
    vph_interval_tag(frame,kind,"start",text); av_log(vph_ctx(x),AV_LOG_INFO,"%s_start: %s\n",kind,text); return true;
}
bool vph_end(uint64_t x,uint64_t frame,uint64_t which,uint64_t pts,uint64_t duration)
{
    const char *kind=which?"out_phase":"mono"; AudioPhaseMeterContext *s=vph_s(x);
    const char *end=av_ts2timestr((int64_t)pts,&s->time_base); const char *len=av_ts2timestr((int64_t)duration,&s->time_base);
    if (frame) { vph_interval_tag(frame,kind,"end",end); vph_interval_tag(frame,kind,"duration",len); }
    av_log(vph_ctx(x),AV_LOG_INFO,"%s_end: %s | %s_duration: %s\n",kind,end,kind,len); return true;
}
bool vph_video_pts(uint64_t x,uint64_t pts,uint64_t *result)
{ AVFilterContext *ctx=vph_ctx(x); *result=av_rescale_q((int64_t)pts,ctx->inputs[0]->time_base,ctx->outputs[1]->time_base); return true; }
bool vph_clone(uint64_t x,uint64_t pts,uint64_t *frame)
{ AVFrame *p=vph_s(x)->out; p->pts=pts; p->duration=1; *frame=(uintptr_t)av_frame_clone(p); return *frame!=0; }
bool vph_release(uint64_t x) { AVFrame *p=vph_frame(x); av_frame_free(&p); return true; }
bool vph_submit(uint64_t x,uint64_t index,uint64_t frame,uint64_t *ret) { *ret=ff_filter_frame(vph_ctx(x)->outputs[index],vph_frame(frame)); return true; }
bool vph_dispose(uint64_t x) { av_frame_free(&vph_s(x)->out); return true; }

static av_cold int init(AVFilterContext *ctx)
{ AudioPhaseMeterContext *s=ctx->priv; uint64_t c; return vive_phase_init((uintptr_t)ctx,s->do_video,&c)?(int)c:AVERROR_BUG; }
static int query_formats(const AVFilterContext *ctx,AVFilterFormatsConfig **in,AVFilterFormatsConfig **out)
{ VPHFormats f={ctx,in,out}; uint64_t c; return vive_phase_formats((uintptr_t)&f,((AudioPhaseMeterContext *)ctx->priv)->do_video,&c)?(int)c:AVERROR_BUG; }
static int config_input(AVFilterLink *in)
{ AudioPhaseMeterContext *s=in->dst->priv; return vive_phase_input((uintptr_t)in->dst,s->duration,in->sample_rate,s->frame_rate.num,s->frame_rate.den,s->do_video)?0:AVERROR_BUG; }
static int config_video_output(AVFilterLink *out)
{
    AudioPhaseMeterContext *s=out->src->priv; uint64_t c;
    return vive_phase_output((uintptr_t)out->src,s->state,sizeof(s->state),s->mpc_str,strlen((const char *)s->mpc_str),
                             AVERROR(EINVAL),&c)?(int)c:AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    AudioPhaseMeterContext *s=ctx->priv; uint64_t c;
    return vive_phase_activate((uintptr_t)ctx,s->state,sizeof(s->state),s->do_video,s->do_phasing_detection,s->nb_samples,
                               s->duration,av_float2int(s->tolerance),av_float2int(s->angle),AVERROR(ENOMEM),FFERROR_NOT_READY,
                               &c)?(int)c:AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx)
{ AudioPhaseMeterContext *s=ctx->priv; vive_phase_uninit((uintptr_t)ctx,s->state,sizeof(s->state),s->do_phasing_detection,s->duration); }
