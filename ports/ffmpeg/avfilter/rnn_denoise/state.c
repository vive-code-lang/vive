/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Import the private layout while linking the registered product's callbacks. */
#define ff_af_arnndn unused_arnndn
#include VIVE_PROBE_SOURCE
#undef ff_af_arnndn
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"

static void ok(int status)
{
    if (status<0) {
        fprintf(stderr,"%s\n",av_err2str(status));
        exit(1);
    }
}

static void dump(const char *tag,const void *data,int size)
{
    printf("%s %d\n",tag,size);
    fwrite(data,1,size,stdout);
}

int main(int argc, char **argv)
{
    FILE *input=fopen(argv[2],"rb");
    if (!input) return 1;
    AVFilterGraph *graph=avfilter_graph_alloc();
    AVFilterContext *src,*filter,*out;
    graph->nb_threads=1;
    ok(avfilter_graph_create_filter(&src,avfilter_get_by_name("abuffer"),"src",
       "sample_rate=48000:sample_fmt=fltp:time_base=1/48000:channel_layout=mono",NULL,graph));
    ok(avfilter_graph_create_filter(&filter,avfilter_get_by_name("arnndn"),"f",argv[1],NULL,graph));
    ok(avfilter_graph_create_filter(&out,avfilter_get_by_name("abuffersink"),"out",NULL,NULL,graph));
    ok(avfilter_link(src,0,filter,0));
    ok(avfilter_link(filter,0,out,0));
    ok(avfilter_graph_config(graph,NULL));
    AudioRNNContext *ctx=filter->priv;
    AVFrame *frame=av_frame_alloc(),*result=av_frame_alloc();
    frame->sample_rate=48000;
    frame->format=AV_SAMPLE_FMT_FLTP;
    frame->nb_samples=480;
    av_channel_layout_default(&frame->ch_layout,1);
    ok(av_frame_get_buffer(frame,0));
    int64_t pts=0;
    while(fread(frame->data[0],4,480,input)==480) {
        frame->pts=pts;pts+=480;
        ok(av_buffersrc_add_frame_flags(src,frame,AV_BUFFERSRC_FLAG_KEEP_REF));
        ok(av_buffersink_get_frame(out,result));
        const DenoiseState *s=&ctx->st[0];
#define STATE(x) dump(#x,&s->x,sizeof(s->x))
        STATE(mem_hp_x); STATE(analysis_mem); STATE(pitch_buf);
        STATE(last_period); STATE(last_gain); STATE(cepstral_mem); STATE(lastg);
        STATE(synthesis_mem); STATE(history);
        dump("output",result->data[0],result->nb_samples*4);
        av_frame_unref(result);
    }
    fclose(input);
    av_frame_free(&frame);
    av_frame_free(&result);
    avfilter_graph_free(&graph);
    return ferror(stdout)!=0;
}
