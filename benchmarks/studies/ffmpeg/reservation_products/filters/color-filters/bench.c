/* Time the registered filter and its actual slice executor on a decoded frame. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"

static AVFilterContext *subject;
static uint64_t slice_ns;
static uint64_t now(void) { struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return 1000000000ULL*t.tv_sec+t.tv_nsec; }
int __real_ff_filter_execute(AVFilterContext *,avfilter_action_func *,void *,int *,int);
int __wrap_ff_filter_execute(AVFilterContext *ctx,avfilter_action_func *fn,void *arg,int *ret,int jobs)
{
    uint64_t begin=now();
    int rc=__real_ff_filter_execute(ctx,fn,arg,ret,jobs);
    if (ctx==subject) slice_ns+=now()-begin;
    return rc;
}
int main(int argc,char **argv)
{
    if (argc!=9) return 2;
    const char *name=argv[1],*fmt=argv[2],*opts=argv[3],*path=argv[4];
    int w=atoi(argv[5]),h=atoi(argv[6]),loops=atoi(argv[7]),groups=atoi(argv[8]);
    enum AVPixelFormat format=av_get_pix_fmt(fmt);
    AVFilterGraph *g=avfilter_graph_alloc();AVFilterContext *a,*b;
    av_log_set_level(AV_LOG_ERROR);g->nb_threads=1;
    char input[128];snprintf(input,sizeof(input),"video_size=%dx%d:pix_fmt=%s:time_base=1/25:pixel_aspect=1/1",w,h,fmt);
    if (avfilter_graph_create_filter(&a,avfilter_get_by_name("buffer"),"in",input,NULL,g)<0 ||
        avfilter_graph_create_filter(&subject,avfilter_get_by_name(name),"measured",opts,NULL,g)<0 ||
        avfilter_graph_create_filter(&b,avfilter_get_by_name("buffersink"),"out",NULL,NULL,g)<0 ||
        avfilter_link(a,0,subject,0)<0 || avfilter_link(subject,0,b,0)<0 || avfilter_graph_config(g,NULL)<0) return 3;
    AVFrame *in=av_frame_alloc(),*out=av_frame_alloc();
    in->width=w;in->height=h;in->format=format;
    const int bytes=av_image_get_buffer_size(format,w,h,1);
    in->buf[0]=av_buffer_alloc(bytes+64);
    FILE *file=fopen(path,"rb");
    if (!in->buf[0] || !file || fread(in->buf[0]->data,1,bytes,file)!=bytes) return 4;
    fclose(file);
    if (av_image_fill_arrays(in->data,in->linesize,in->buf[0]->data,format,w,h,1)!=bytes) return 5;
    uint8_t *pixels=malloc(bytes);
    for (int group=0;group<groups;group++) {
        uint64_t begin=now();slice_ns=0;
        for (int i=0;i<loops;i++) {
            in->pts=group*loops+i;
            if (av_buffersrc_add_frame_flags(a,in,AV_BUFFERSRC_FLAG_KEEP_REF)<0 || av_buffersink_get_frame(b,out)<0) return 6;
            if (i+1<loops) av_frame_unref(out);
        }
        uint64_t total=now()-begin,tally=0;
        if (av_image_copy_to_buffer(pixels,bytes,(const uint8_t *const *)out->data,out->linesize,format,w,h,1)!=bytes) return 7;
        for (int i=0;i<bytes;i++) tally+=pixels[i];
        printf("%"PRIu64" %"PRIu64" %"PRIu64"\n",total,slice_ns,tally);
        av_frame_unref(out);
    }
    av_frame_free(&in);av_frame_free(&out);avfilter_graph_free(&g);free(pixels);return 0;
}
