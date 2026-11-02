#ifdef VIVE_FILTER_PROOF
#include "frame_proof.h"
#endif
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/dict.h"
#include "libavutil/log.h"

static uint64_t ns(void)
{
    struct timespec time;
    clock_gettime(CLOCK_MONOTONIC_RAW,&time);
    return (uint64_t)time.tv_sec*1000000000+time.tv_nsec;
}
int main(int argc,char **argv)
{
    if (argc!=7) return 2;
    int audio=!strcmp(argv[1],"ametadata"), loops=atoi(argv[5]);
    const char *input=audio?"sample_rate=48000:sample_fmt=s16:channel_layout=stereo:time_base=1/48000":
                           "video_size=64x48:pix_fmt=gray:time_base=1/25:pixel_aspect=1/1";
    AVFilterGraph *g=avfilter_graph_alloc();
    AVFilterContext *src,*filter,*sink;
    av_log_set_level(AV_LOG_ERROR); g->nb_threads=1;
    if (avfilter_graph_create_filter(&src,avfilter_get_by_name(audio?"abuffer":"buffer"),"a",input,NULL,g)<0 ||
        avfilter_graph_create_filter(&filter,avfilter_get_by_name(argv[1]),"f",argv[2],NULL,g)<0 ||
        avfilter_graph_create_filter(&sink,avfilter_get_by_name(audio?"abuffersink":"buffersink"),"b",NULL,NULL,g)<0 ||
        avfilter_link(src,0,filter,0)<0 || avfilter_link(filter,0,sink,0)<0 || avfilter_graph_config(g,NULL)<0) return 3;
    AVFrame *in=av_frame_alloc(),*out=av_frame_alloc();
    if (audio) {
        in->format=AV_SAMPLE_FMT_S16;in->sample_rate=48000;in->nb_samples=256;
        av_channel_layout_default(&in->ch_layout,2);
    } else {
        in->format=AV_PIX_FMT_GRAY8;in->width=64;in->height=48;
    }
    if (av_frame_get_buffer(in,0)<0) return 4;
    FILE *file=fopen(argv[6],"rb");
    int bytes=audio?1024:3072;
    if (!file || fread(in->data[0],1,bytes,file)!=(size_t)bytes) return 5;
    fclose(file);
    for (int i=0;i<atoi(argv[4]);i++) {
        char key[32];
        snprintf(key,sizeof(key),"actual.%d",i);
        av_dict_set(&in->metadata,key,"measured",0);
    }
    if (strcmp(argv[3],"-"))
        av_dict_set(&in->metadata,"key",argv[3],0);
    for (int group=0;group<6;group++) {
        uint64_t total=0,begin=ns();
        for (int i=0;i<loops;i++) {
            in->pts=(int64_t)(group*loops+i)*(audio?256:1);
            if (av_buffersrc_add_frame_flags(src,in,AV_BUFFERSRC_FLAG_KEEP_REF)<0 ||
                av_buffersink_get_frame(sink,out)<0) return 6;
            const AVDictionaryEntry *e=av_dict_get(out->metadata,"key",NULL,0);
            total+=out->data[0][0]+av_dict_count(out->metadata)+(e?strlen(e->value):0);
#ifdef VIVE_FILTER_PROOF
            write_frame(out);
#endif
            av_frame_unref(out);
        }
#ifndef VIVE_FILTER_PROOF
        printf("%"PRIu64" %"PRIu64"\n",ns()-begin,total);
#endif
    }
    av_frame_free(&out);av_frame_free(&in);avfilter_graph_free(&g);
    return 0;
}
