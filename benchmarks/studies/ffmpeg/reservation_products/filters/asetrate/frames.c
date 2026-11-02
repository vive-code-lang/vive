/* Exercise registered asetrate configuration, metadata, frame transfer, and end of stream. */
#include "libavutil/opt.h"
#include "libavfilter/filters.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t *incoming;
static int callbacks, same_pointer, report_rate, deny_transfer;
static int64_t report_pts, report_duration;
int __real_ff_filter_frame(AVFilterLink *link, AVFrame *frame);
int __wrap_ff_filter_frame(AVFilterLink *link, AVFrame *frame)
{
    if(!strcmp(link->src->filter->name,"asetrate")) {
        callbacks++; same_pointer=frame->data[0]==incoming;
        report_rate=frame->sample_rate; report_pts=frame->pts;report_duration=frame->duration;
        if(deny_transfer){av_frame_free(&frame);return AVERROR(EIO);}
    }
    return __real_ff_filter_frame(link,frame);
}
int main(int argc,char **argv)
{
    if(argc!=9)return 2;
    int in_rate=atoi(argv[1]),out_rate=atoi(argv[2]);
    int num=atoi(argv[3]),den=atoi(argv[4]),reset=atoi(argv[6]),keep=atoi(argv[7]);
    deny_transfer=atoi(argv[8]);
    int64_t pts=strtoll(argv[5],NULL,10);
    AVFilterGraph *graph=avfilter_graph_alloc();graph->nb_threads=1;
    AVFilterContext *source,*rate,*sink;
    char args[128],rate_name[40];
    snprintf(args,sizeof(args),"time_base=%d/%d:sample_rate=%d:sample_fmt=s16:channel_layout=stereo",num,den,in_rate);
    snprintf(rate_name,sizeof(rate_name),"r=%d",out_rate);
    if(avfilter_graph_create_filter(&source,avfilter_get_by_name("abuffer"),"source",args,NULL,graph)<0||
       avfilter_graph_create_filter(&rate,avfilter_get_by_name("asetrate"),"rate",rate_name,NULL,graph)<0||
       avfilter_graph_create_filter(&sink,avfilter_get_by_name("abuffersink"),"sink",NULL,NULL,graph)<0||
       avfilter_link(source,0,rate,0)<0||avfilter_link(rate,0,sink,0)<0||avfilter_graph_config(graph,NULL)<0)return 3;
    if(reset){
        AVFilterLink *in=rate->inputs[0],*out=rate->outputs[0];
        in->time_base=reset==1?(AVRational){1,in_rate}:(AVRational){num,den};
        if(rate->output_pads[0].config_props(out)<0)return 4;
    }
    AVFrame *in=av_frame_alloc(),*result=av_frame_alloc();
    in->format=AV_SAMPLE_FMT_S16;in->sample_rate=in_rate;in->nb_samples=31;
    av_channel_layout_default(&in->ch_layout,2);
    if(av_frame_get_buffer(in,0)<0)return 5;
    for(int i=0;i<124;i++)in->data[0][i]=(uint8_t)(13*i+7);
    av_dict_set(&in->metadata,"kept","asetrate",0);
    in->pts=pts;in->duration=31;incoming=in->data[0];
    AVBufferRef *held=keep?av_buffer_ref(in->buf[0]):NULL;
    // Feed the real registered input pad directly so libavfilter's source cannot invent a timestamp.
    int send=rate->input_pads[0].filter_frame(rate->inputs[0],in);in=NULL;
    int read=send<0?send:av_buffersink_get_frame(sink,result);
    int wrong=0,meta=0;
    if(!read){
        for(int i=0;i<124;i++)wrong+=result->data[0][i]!=(uint8_t)(13*i+7);
        meta=!!av_dict_get(result->metadata,"kept",NULL,0);
    }
    AVRational clock=av_buffersink_get_time_base(sink);
    av_frame_free(&result);avfilter_graph_free(&graph);
    int held_refs=held?av_buffer_get_ref_count(held):0;
    printf("clock=%d/%d send=%d read=%d callbacks=%d same=%d rate=%d pts=%"PRId64" duration=%"PRId64" wrong=%d meta=%d held=%d\n",clock.num,clock.den,send,read,callbacks,same_pointer,report_rate,report_pts,report_duration,wrong,meta,held_refs);
    av_buffer_unref(&held);
    return wrong||callbacks!=1||!same_pointer||(keep&&held_refs!=1);
}
