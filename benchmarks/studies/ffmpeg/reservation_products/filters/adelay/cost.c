/* Exercise actual audio delay histories, including frame property allocation failures. */
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/filters.h"
#include "libavutil/frame.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mathematics.h"
#include "libavutil/samplefmt.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int copying, deny_property, denied, copied;
static int deny_output;
int __real_av_frame_copy_props(AVFrame *,const AVFrame *);
AVBufferRef *__real_av_buffer_alloc(size_t);
AVFrame *__real_ff_get_audio_buffer(AVFilterLink *,int);

int __wrap_av_frame_copy_props(AVFrame *dst,const AVFrame *src)
{
    int match=!!av_frame_get_side_data(src,AV_FRAME_DATA_A53_CC);
    if(match){copying++;copied++;}
    int ret=__real_av_frame_copy_props(dst,src);
    if(match)copying--;
    return ret;
}
AVBufferRef *__wrap_av_buffer_alloc(size_t bytes)
{
    if(copying&&deny_property&&bytes==13){denied++;deny_property=0;return NULL;}
    return __real_av_buffer_alloc(bytes);
}
AVFrame *__wrap_ff_get_audio_buffer(AVFilterLink *link,int n)
{
    if(deny_output&&link->src&&!strcmp(link->src->filter->name,"adelay")){
        denied++;deny_output=0;return NULL;
    }
    return __real_ff_get_audio_buffer(link,n);
}
static void sample(uint8_t *dst,int fmt,int chan,int pos)
{
    switch(fmt){
    case AV_SAMPLE_FMT_U8P: *dst=(pos*17+chan*29+5)&255; break;
    case AV_SAMPLE_FMT_S16P: {int16_t v=pos*19+chan*23+7;memcpy(dst,&v,2);break;}
    case AV_SAMPLE_FMT_S32P: {int32_t v=pos*97+chan*57+277;memcpy(dst,&v,4);break;}
    case AV_SAMPLE_FMT_FLTP: {float v=(pos*41+chan*79+17)/1024.f;memcpy(dst,&v,4);break;}
    case AV_SAMPLE_FMT_DBLP: {double v=(pos*111+chan*211+5)/8192.;memcpy(dst,&v,8);break;}
    }
}
static int drain(AVFilterContext *sink,int stage,int channels,FILE *wires[2],AVFrame **held)
{
    int ret;
    AVFrame *out=av_frame_alloc();
    while((ret=av_buffersink_get_frame(sink,out))==0){
        int bytes=out->nb_samples*av_get_bytes_per_sample(out->format);
        for(int c=0;c<channels;c++)fwrite(out->extended_data[c],1,bytes,wires[c]);
        const AVFrameSideData *side=av_frame_get_side_data(out,AV_FRAME_DATA_A53_CC);
        const AVDictionaryEntry *tag=av_dict_get(out->metadata,"token",NULL,0);
        printf("out stage=%d pts=%"PRId64" duration=%"PRId64" samples=%d tag=%d side=%d\n",stage,out->pts,out->duration,out->nb_samples,tag?atoi(tag->value):-1,side&&side->size==13?side->data[0]:-1);
        if(!*held)*held=av_frame_clone(out);
        av_frame_unref(out);
    }
    av_frame_free(&out);return ret;
}
int main(int argc,char **argv)
{
    if(argc!=10)return 2;
    int fmt=av_get_sample_fmt(argv[1]),delay=atoi(argv[2]),at=atoi(argv[3]),next=atoi(argv[4]),fault=atoi(argv[5]),base=atoi(argv[6]),keep=atoi(argv[7]);
    const char *prefix=argv[8];int lens[8]; for (int i=0;i<8;i++) lens[i]=atoi(argv[9]);
    char spec[128],media[1000],text[20];
    AVFilterGraph *g=avfilter_graph_alloc();g->nb_threads=1;
    AVFilterContext *src,*filter,*sink;
    snprintf(spec,sizeof(spec),"sample_fmt=%s:sample_rate=48000:time_base=1/48000:channel_layout=stereo",argv[1]);
    if(avfilter_graph_create_filter(&src,avfilter_get_by_name("abuffer"),"in",spec,NULL,g)<0)return 3;
    snprintf(spec,sizeof(spec),"delays=%dS|%dS",base,delay);
    if(avfilter_graph_create_filter(&filter,avfilter_get_by_name("adelay"),"delay",spec,NULL,g)<0||
       avfilter_graph_create_filter(&sink,avfilter_get_by_name("abuffersink"),"out",NULL,NULL,g)<0||
       avfilter_link(src,0,filter,0)<0||avfilter_link(filter,0,sink,0)<0||avfilter_graph_config(g,NULL)<0)return 4;
    FILE *files[2];
    for(int c=0;c<2;c++){snprintf(media,sizeof(media),"%s.%d",prefix,c);files[c]=fopen(media,"wb");if(!files[c])return 5;}
    int pos=0,status=0,calls=0;AVFrame *held=NULL;AVBufferRef *source_hold=NULL;
    for(unsigned step=0;step<sizeof(lens)/sizeof(lens[0]);step++){
        if((int)step==at){
            snprintf(spec,sizeof(spec),"0S|%dS",next);
            int ret=avfilter_graph_send_command(g,"delay","delays",spec,text,sizeof(text),0);
            printf("command stage=%u ret=%d\n",step,ret);
        }
        AVFrame *in=av_frame_alloc();in->format=fmt;in->sample_rate=48000;in->nb_samples=lens[step];in->pts=pos;in->duration=lens[step];
        av_channel_layout_default(&in->ch_layout,2);if(av_frame_get_buffer(in,0)<0)return 6;
        for(int c=0;c<2;c++)for(int j=0;j<in->nb_samples;j++)sample(in->extended_data[c]+j*av_get_bytes_per_sample(fmt),fmt,c,pos+j);
        snprintf(text,sizeof(text),"%u",step);av_dict_set(&in->metadata,"token",text,0);
        AVFrameSideData *sd=av_frame_new_side_data(in,AV_FRAME_DATA_A53_CC,13);
        if(!sd)return 7;
        memset(sd->data,91+step,13);
        if(keep&&!source_hold)source_hold=av_buffer_ref(in->buf[0]);
        if(step==2&&fault==1)deny_property=1;
        if(step==2&&fault==2)deny_output=1;
        status=av_buffersrc_add_frame_flags(src,in,keep?AV_BUFFERSRC_FLAG_KEEP_REF:0);
        av_frame_free(&in);
        if(status<0)break;
        calls++;
        status=drain(sink,step,2,files,&held);
        pos+=lens[step];
        if(status!=AVERROR(EAGAIN))break;
    }
    if(status==AVERROR(EAGAIN)){
        av_buffersrc_close(src,pos,0);
        status=drain(sink,8,2,files,&held);
    }
    avfilter_graph_free(&g);
    int owner=source_hold?av_buffer_get_ref_count(source_hold):0;
    int held_size=held?held->nb_samples:0;
    printf("status=%d writes=%d copied=%d denied=%d owner=%d held=%d\n",status,calls,copied,denied,owner,held_size);
    av_buffer_unref(&source_hold);av_frame_free(&held);fclose(files[0]);fclose(files[1]);return 0;
}
