/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intreadwrite.h"
#include "showwaves.h"

static AVFilterContext *vwx_ctx(uint64_t x) { return (AVFilterContext *)(uintptr_t)x; }
static ShowWavesContext *vwx_s(uint64_t x) { return vwx_ctx(x)->priv; }
static AVFrame *vwx_frame(uint64_t x) { return (AVFrame *)(uintptr_t)x; }
static size_t vwx_bytes(ShowWavesContext *s)
{
    AVFrame *p=s->outpicref;
    return (size_t)(p->height-1)*p->linesize[0]+(size_t)p->width*s->pixstep;
}

bool vwx_picture_mode(uint64_t raw)
{
    ShowWavesContext *s=vwx_s(raw);
    s->single_pic=1;
    s->mode=MODE_CENTERED_LINE;
    return true;
}
typedef struct { AVFilterFormatsConfig *input, *output; } VWXFormats;
bool vwx_input_format(uint64_t key, uint64_t *code)
{
    VWXFormats *f=(VWXFormats *)(uintptr_t)key;
    static const enum AVSampleFormat values[]={AV_SAMPLE_FMT_S16,AV_SAMPLE_FMT_NONE};
    *code=ff_formats_ref(ff_make_sample_format_list(values),&f->input->formats);
    return true;
}
bool vwx_output_formats(uint64_t key, uint64_t *code)
{
    VWXFormats *f=(VWXFormats *)(uintptr_t)key;
    static const enum AVPixelFormat values[]={AV_PIX_FMT_RGBA,AV_PIX_FMT_GRAY8,AV_PIX_FMT_NONE};
    *code=ff_formats_ref(ff_make_pixel_format_list(values),&f->output->formats);
    return true;
}
bool vwx_storage(uint64_t raw, uint64_t words, uint64_t channels)
{
    ShowWavesContext *s=vwx_s(raw);
    uint8_t *previous=av_calloc(channels,sizeof(uint16_t));
    uint8_t *history=av_calloc(words,sizeof(uint16_t));
    uint8_t *fg=av_calloc(channels,4);
    if (!previous || !history || !fg) {
        av_free(previous); av_free(history); av_free(fg);
        return false;
    }
    av_free(s->previous); av_free(s->history); av_free(s->fg);
    s->previous=previous;
    s->history=history;
    s->history_nb_samples=words;
    s->fg=fg;
    return true;
}
bool vwx_sums(uint64_t raw, uint64_t channels)
{
    ShowWavesContext *s=vwx_s(raw);
    av_freep(&s->sums);
    s->sums=av_calloc(channels,sizeof(uint64_t));
    return s->sums != NULL;
}
bool vwx_configure_link(uint64_t raw, uint64_t n, uint64_t d, uint64_t fn, uint64_t fd)
{
    AVFilterContext *ctx=vwx_ctx(raw);
    AVFilterLink *out=ctx->outputs[0];
    ShowWavesContext *s=ctx->priv;
    s->n=(AVRational){n,d};
    ff_filter_link(out)->frame_rate=(AVRational){fn,fd};
    out->time_base=av_inv_q(ff_filter_link(out)->frame_rate);
    out->sample_aspect_ratio=(AVRational){1,1};
    out->w=s->w; out->h=s->h;
    s->pixstep=out->format == AV_PIX_FMT_RGBA ? 4 : 1;
    av_log(ctx,AV_LOG_VERBOSE,"s:%dx%d r:%f n:%f\n",s->w,s->h,av_q2d(ff_filter_link(out)->frame_rate),av_q2d(s->n));
    return true;
}
bool vwx_colors(uint64_t raw, uint64_t intensity, uint64_t channels)
{
    ShowWavesContext *s=vwx_s(raw);
    return vive_wave_colors(raw,(const uint8_t *)s->colors,strlen(s->colors),s->fg,4*channels,
                            channels,s->pixstep,intensity);
}
bool vwx_parse_color(uint64_t raw, const uint8_t *name, size_t length, uint64_t previous, uint64_t *result)
{
    uint8_t rgba[4];
    AV_WL32(rgba,(uint32_t)previous);
    av_parse_color(rgba,(const char *)name,length,vwx_ctx(raw));
    *result=AV_RL32(rgba);
    return true;
}
bool vwx_backward(uint64_t raw, uint64_t *status) { *status=ff_outlink_get_status(vwx_ctx(raw)->outputs[0]); return true; }
bool vwx_stop(uint64_t raw, uint64_t status) { ff_inlink_set_status(vwx_ctx(raw)->inputs[0],status); return true; }
bool vwx_consume(uint64_t raw, uint64_t n, uint64_t *frame, uint64_t *status)
{
    AVFrame *in=NULL;
    *status=ff_inlink_consume_samples(vwx_ctx(raw)->inputs[0],n,n,&in);
    *frame=(uintptr_t)in;
    return true;
}
bool vwx_forward_status(uint64_t raw, uint64_t *closed)
{
    AVFilterContext *ctx=vwx_ctx(raw);
    int status; int64_t pts;
    *closed=ff_inlink_acknowledge_status(ctx->inputs[0],&status,&pts);
    if (*closed) ff_outlink_set_status(ctx->outputs[0],status,pts);
    return true;
}
bool vwx_wanted(uint64_t raw, uint64_t *yes) { *yes=ff_outlink_frame_wanted(vwx_ctx(raw)->outputs[0]); return true; }
bool vwx_request(uint64_t raw) { ff_inlink_request_frame(vwx_ctx(raw)->inputs[0]); return true; }
bool vwx_request_one(uint64_t raw, uint64_t *code) { *code=ff_request_frame(vwx_ctx(raw)->inputs[0]); return true; }
bool vwx_has_picture(uint64_t raw, uint64_t *has) { *has=vwx_s(raw)->outpicref!=NULL; return true; }
bool vwx_new_picture(uint64_t raw)
{
    AVFilterLink *out=vwx_ctx(raw)->outputs[0];
    vwx_s(raw)->outpicref=ff_get_video_buffer(out,out->w,out->h);
    return vwx_s(raw)->outpicref!=NULL;
}
bool vwx_prepare(uint64_t raw)
{
    ShowWavesContext *s=vwx_s(raw);
    AVFrame *p=s->outpicref;
    return vive_wave_clear(p->data[0],vwx_bytes(s),p->linesize[0],p->width,p->height,s->pixstep);
}
bool vwx_trace(uint64_t raw, uint64_t input, uint64_t *delay)
{
    ShowWavesContext *s=vwx_s(raw);
    AVFrame *in=vwx_frame(input), *p=s->outpicref;
    const int channels=in->ch_layout.nb_channels;
    return vive_wave_stream(in->data[0],(size_t)in->nb_samples*channels*sizeof(int16_t),p->data[0],vwx_bytes(s),
                            s->history,(size_t)s->history_nb_samples*2,s->previous,(size_t)channels*2,
                            s->state,sizeof(s->state),s->fg,(size_t)channels*4,p->linesize[0],p->width,p->height,
                            channels,s->pixstep,s->mode,s->scale,s->draw_mode,s->split_channels,s->n.num,s->n.den,
                            HAVE_BIGENDIAN,delay);
}
bool vwx_pts(uint64_t frame, uint64_t *pts) { *pts=vwx_frame(frame)->pts; return true; }
bool vwx_submit(uint64_t raw, uint64_t time, uint64_t delay, uint64_t *code)
{
    AVFilterContext *ctx=vwx_ctx(raw);
    ShowWavesContext *s=ctx->priv;
    AVFrame *p=s->outpicref;
    p->duration=1;
    p->pts=av_rescale_q((int64_t)(time+delay),ctx->inputs[0]->time_base,ctx->outputs[0]->time_base);
    s->outpicref=NULL;
    *code=ff_filter_frame(ctx->outputs[0],p);
    return true;
}
bool vwx_release(uint64_t frame) { AVFrame *p=vwx_frame(frame); av_frame_free(&p); return true; }

bool vwx_enqueue(uint64_t raw, uint64_t frame, uint64_t *count)
{
    ShowWavesContext *s=vwx_s(raw);
    struct frame_node *node=av_malloc(sizeof(*node));
    if (!node) return false;
    node->frame=vwx_frame(frame);
    node->next=NULL;
    if (s->last_frame) s->last_frame->next=node;
    else s->audio_frames=node;
    s->last_frame=node;
    *count=node->frame->nb_samples;
    return true;
}
bool vwx_first_node(uint64_t raw, uint64_t *node) { *node=(uintptr_t)vwx_s(raw)->audio_frames; return true; }
bool vwx_scan_node(uint64_t raw, uint64_t handle, uint64_t per_column, uint64_t last, uint64_t *next)
{
    ShowWavesContext *s=vwx_s(raw);
    struct frame_node *node=(struct frame_node *)(uintptr_t)handle;
    AVFrame *p=s->outpicref, *in=node->frame;
    const int channels=in->ch_layout.nb_channels;
    *next=(uintptr_t)node->next;
    return vive_wave_accumulate(in->data[0],(size_t)in->nb_samples*channels*2,p->data[0],vwx_bytes(s),
                                s->previous,(size_t)channels*2,s->sums,(size_t)channels*8,s->state+40,16,
                                s->fg,(size_t)channels*4,p->linesize[0],p->width,p->height,channels,s->pixstep,
                                s->scale,s->draw_mode,s->split_channels,s->filter_mode,per_column,last,HAVE_BIGENDIAN);
}
bool vwx_too_few(uint64_t raw) { av_log(vwx_ctx(raw),AV_LOG_ERROR,"Too few samples\n"); return true; }
bool vwx_log_columns(uint64_t raw, uint64_t samples)
{
    av_log(vwx_ctx(raw),AV_LOG_DEBUG,"Create frame averaging %"PRIu64" samples per column\n",samples);
    return true;
}
bool vwx_pop(uint64_t raw, uint64_t *handle)
{
    ShowWavesContext *s=vwx_s(raw);
    struct frame_node *node=s->audio_frames;
    *handle=0;
    if (node) {
        *handle=(uintptr_t)node->frame;
        s->audio_frames=node->next;
        av_free(node);
    }
    return true;
}
bool vwx_dispose(uint64_t raw)
{
    ShowWavesContext *s=vwx_s(raw);
    s->last_frame=NULL;
    av_frame_free(&s->outpicref);
    av_freep(&s->previous); av_freep(&s->history); av_freep(&s->fg); av_freep(&s->sums);
    return true;
}
static av_cold int init(AVFilterContext *ctx)
{
    return vive_wave_init((uintptr_t)ctx,!strcmp(ctx->filter->name,"showwavespic")) ? 0 : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx) { vive_wave_uninit((uintptr_t)ctx); }
static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    VWXFormats job={in[0],out[0]};
    uint64_t code;
    return vive_wave_formats((uintptr_t)&job,&code) ? (int)code : AVERROR_BUG;
}
static int config_output(AVFilterLink *out)
{
    AVFilterContext *ctx=out->src;
    AVFilterLink *in=ctx->inputs[0];
    ShowWavesContext *s=ctx->priv;
    uint64_t code;
    return vive_wave_config((uintptr_t)ctx,s->state,sizeof(s->state),s->single_pic,in->sample_rate,s->w,in->ch_layout.nb_channels,
                            s->n.num,s->n.den,s->rate.num,s->rate.den,s->split_channels,s->draw_mode,AVERROR(ENOMEM),AVERROR(EINVAL),&code)
               ? (int)code : AVERROR_BUG;
}
#if CONFIG_SHOWWAVES_FILTER
static int activate(AVFilterContext *ctx)
{
    ShowWavesContext *s=ctx->priv;
    uint64_t code;
    return vive_wave_activate((uintptr_t)ctx,s->state,sizeof(s->state),s->w,s->n.num,s->n.den,
                              AVERROR(ENOMEM),FFERROR_NOT_READY,&code) ? (int)code : AVERROR_BUG;
}
#endif
#if CONFIG_SHOWWAVESPIC_FILTER
static int request_frame(AVFilterLink *out)
{
    ShowWavesContext *s=out->src->priv;
    uint64_t code;
    return vive_wave_picture_request((uintptr_t)out->src,s->state,sizeof(s->state),s->w,AVERROR_EOF,AVERROR(EINVAL),&code)
               ? (int)code : AVERROR_BUG;
}
static int showwavespic_config_input(AVFilterLink *in)
{
    uint64_t code;
    return vive_wave_picture_config((uintptr_t)in->dst,in->ch_layout.nb_channels,AVERROR(ENOMEM),&code) ? (int)code : AVERROR_BUG;
}
static int showwavespic_filter_frame(AVFilterLink *in, AVFrame *audio)
{
    ShowWavesContext *s=in->dst->priv;
    uint64_t code;
    return vive_wave_picture_input((uintptr_t)in->dst,s->state,sizeof(s->state),(uintptr_t)audio,AVERROR(ENOMEM),&code)
               ? (int)code : AVERROR_BUG;
}
#endif
