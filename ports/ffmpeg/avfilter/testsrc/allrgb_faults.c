/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/buffer.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/avfilter_internal.h"
#include "libavfilter/drawutils.h"
#include "libavfilter/filters.h"
#include "libavfilter/video.h"
#include "testsrc_context.h"

static TestSourceContext *source;
static AVFilterLink *output;
static int enabled, fail_get, fail_clone, fail_queue, first = 1;
static void (*original_fill)(AVFilterContext *, AVFrame *);
static void event(const char *name, int64_t a, int64_t b, int64_t c)
{
    if (!enabled) return;
    printf("%s[\"%s\",%"PRId64",%"PRId64",%"PRId64"]",first?"":",",name,a,b,c);
    first=0;
}
AVFrame *__real_ff_get_video_buffer(AVFilterLink *,int,int);
AVFrame *__wrap_ff_get_video_buffer(AVFilterLink *link,int w,int h)
{
    if (!enabled || link!=output)return __real_ff_get_video_buffer(link,w,h);
    int fault=fail_get;fail_get=0;
    if (fault)av_max_alloc(1);
    AVFrame *f=__real_ff_get_video_buffer(link,w,h);
    if (fault)av_max_alloc(INT_MAX);
    event("alloc",w,h,!!f);
    if(f){f->flags=AV_FRAME_FLAG_CORRUPT|AV_FRAME_FLAG_INTERLACED;f->duration=77;f->pict_type=AV_PICTURE_TYPE_B;f->sample_aspect_ratio=(AVRational){5,9};}
    return f;
}
AVFrame *__real_av_frame_clone(const AVFrame *);
AVFrame *__wrap_av_frame_clone(const AVFrame *src)
{
    if(!enabled || src!=source->picref)return __real_av_frame_clone(src);
    int fault=fail_clone;fail_clone=0;
    if(fault)av_max_alloc(1);
    AVFrame *f=__real_av_frame_clone(src);
    if(fault)av_max_alloc(INT_MAX);
    event("clone",!!f,av_buffer_get_ref_count(src->buf[0]),src->data[0][11]);
    return f;
}
int __real_ff_filter_frame(AVFilterLink*,AVFrame*);
int __wrap_ff_filter_frame(AVFilterLink *link,AVFrame *frame)
{
    if(!enabled || link!=output)return __real_ff_filter_frame(link,frame);
    FFFrameQueueGlobal *global=ff_link_internal(link)->fifo.global;uint64_t max=global->max_queued;
    if(fail_queue){global->max_queued=global->queued;fail_queue=0;}
    event("transfer",source->pts,source->nb_frame,frame->pts);event("metadata",frame->duration,frame->flags,frame->pict_type);
    event("sample-aspect",frame->sample_aspect_ratio.num,frame->sample_aspect_ratio.den,frame->data[0][11]);
    int rc=__real_ff_filter_frame(link,frame);global->max_queued=max;event("queue-result",rc,global->queued,0);return rc;
}
void __real_av_frame_free(AVFrame **);
void __wrap_av_frame_free(AVFrame **frame)
{
    if(enabled && frame==&source->picref)event("release-cache",!!*frame,*frame?av_buffer_get_ref_count((*frame)->buf[0]):0,source->draw_once_reset);
    __real_av_frame_free(frame);
}
void __real_av_freep(void *);
void __wrap_av_freep(void *field)
{
    if(enabled && field==&source->lut)event("release-lut",!!source->lut,!!source->picref,0);
    __real_av_freep(field);
}
static void observed_fill(AVFilterContext *ctx,AVFrame *f)
{
    event("paint",f==source->picref,f->duration,f->flags);original_fill(ctx,f);
}
static int step(AVFilterContext *ctx,int want)
{
    if(want)ff_inlink_request_frame(output);
    int ret=fffilter(ctx->filter)->activate(ctx);
    event("activate",ret,source->pts,source->nb_frame);
    event("state",!!source->picref,source->draw_once_reset,source->picref?av_buffer_get_ref_count(source->picref->buf[0]):0);
    FilterLinkInternal *l=ff_link_internal(output);event("link-status",l->status_in,l->status_in_pts,l->fifo.queued);
    return ret;
}
static AVFrame *receive(void)
{
    AVFrame *frame=NULL;av_assert0(ff_inlink_consume_frame(output,&frame)==1);
    av_assert0(frame->duration==1 && frame->pict_type==AV_PICTURE_TYPE_I);
    av_assert0(frame->flags==(AV_FRAME_FLAG_CORRUPT|AV_FRAME_FLAG_KEY));
    av_assert0(frame->sample_aspect_ratio.num==7&&frame->sample_aspect_ratio.den==5);
    event("received",frame->pts,av_buffer_get_ref_count(frame->buf[0]),frame->data[0][11]);return frame;
}
int main(int argc,char **argv)
{
    av_assert0(argc==2);const char *which=argv[1];int warm=!strncmp(which,"warm-",5)||!strncmp(which,"reset-",6);
    AVFilterGraph *g=avfilter_graph_alloc();AVFilterContext *ctx,*sink;av_assert0(g);g->nb_threads=1;
    av_assert0(!avfilter_graph_create_filter(&ctx,avfilter_get_by_name("allrgb"),"allrgb","rate=30000/1001:sar=7/5",NULL,g));
    av_assert0(!avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),"sink",NULL,NULL,g));
    av_assert0(!avfilter_link(ctx,0,sink,0)&&!avfilter_graph_config(g,NULL));
    source=ctx->priv;output=ctx->outputs[0];original_fill=source->fill_picture_fn;source->fill_picture_fn=observed_fill;
    printf("{\"case\":\"%s\",\"format\":\"%s\",\"geometry\":[%d,%d],\"timebase\":[%d,%d],\"rate\":[%d,%d],\"map\":[%u,%u,%u,%u],\"events\":[",which,av_get_pix_fmt_name(output->format),source->w,source->h,output->time_base.num,output->time_base.den,ff_filter_link(output)->frame_rate.num,ff_filter_link(output)->frame_rate.den,source->rgba_map[0],source->rgba_map[1],source->rgba_map[2],source->rgba_map[3]);
    enabled=1;source->lut=av_malloc(32);av_assert0(source->lut);
    AVFrame *held=NULL,*frame=NULL;
    if(warm){av_assert0(!step(ctx,1));held=receive();}
    if(!strncmp(which,"reset-",6))source->draw_once_reset=1;
    if(!strncmp(which,"uncached-",9))source->draw_once=0;
    if(strstr(which,"alloc"))fail_get=1;
    if(strstr(which,"clone"))fail_clone=1;
    if(strstr(which,"queue"))fail_queue=1;
    if(!strcmp(which,"no-demand")||!strcmp(which,"eof-zero"))source->duration=0;
    if(!strcmp(which,"reset-eof"))source->duration=33367;
    if(!strcmp(which,"rounded-less")){source->duration=33368;source->pts=1;}
    if(!strcmp(which,"rounded-equal")){source->duration=33367;source->pts=1;}
    if(!strcmp(which,"negative-pts")){source->duration=0;source->pts=-1;}
    if(!strcmp(which,"extreme-rounded")){source->duration=0;source->pts=INT64_MAX-1;}
    if(!strcmp(which,"count-wrap")){source->nb_frame=UINT_MAX;source->pts=INT64_MAX-1;}
    if(!strcmp(which,"pts-overflow")){source->pts=INT64_MAX;source->duration=-1;}
    int want=strcmp(which,"no-demand")!=0;int ret=step(ctx,want);
    if(!ret && ff_link_internal(output)->fifo.queued)frame=receive();
    if(ret==AVERROR(ENOMEM)){
        av_assert0(!step(ctx,1));frame=receive();
    }
    if(held && frame)event("held-data",held->data[0]==frame->data[0],held->buf[0]==frame->buf[0],held->data[0][11]);
    avfilter_graph_free(&g);enabled=0;
    if(held)av_assert0(held->data[0][11]==0);
    printf("],\"frame_struct_bytes\":%zu,\"held_refs_after_graph\":%d,\"output_refs_after_graph\":%d}\n",sizeof(AVFrame),held?av_buffer_get_ref_count(held->buf[0]):0,frame?av_buffer_get_ref_count(frame->buf[0]):0);
    av_frame_free(&frame);av_frame_free(&held);
}
