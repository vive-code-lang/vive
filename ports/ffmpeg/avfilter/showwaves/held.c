/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/adler32.h"

typedef struct Pictures {
    AVFrame *held;
    uint32_t first;
    int n;
} Pictures;

static uint32_t checksum(const AVFrame *p)
{
    int bytes=p->format==AV_PIX_FMT_RGBA ? 4 : 1;
    uint32_t sum=1;
    for (int y=0;y<p->height;y++)
        sum=av_adler32_update(sum,p->data[0]+(size_t)y*p->linesize[0],p->width*bytes);
    return sum;
}

static int pull(AVFilterContext *sink, AVFrame *out, Pictures *p, int closed)
{
    int rc;
    while ((rc=av_buffersink_get_frame(sink,out))>=0) {
        uint32_t visible=checksum(out);
        printf("image %d %"PRId64" %"PRId64" %d %08x\n",p->n++,out->pts,out->duration,out->format,visible);
        if (!p->held) {
            if (!(p->held=av_frame_clone(out))) return 1;
            p->first=visible;
        } else if (p->held->data[0]==out->data[0] || p->first!=checksum(p->held)) {
            return 1;
        }
        av_frame_unref(out);
    }
    return rc!=(closed ? AVERROR_EOF : AVERROR(EAGAIN));
}

static int run(int mode, int single, int gray)
{
    const int sizes[]={23, 89, 1, 175, 107, 83, 331, 27};
    const char *name=single ? "showwavespic" : "showwaves";
    const char *opts=single ? "s=31x55:split_channels=1:draw=full:filter=peak:scale=sqrt" :
                               "s=37x55:split_channels=1:n=17/9:mode=p2p:scale=log";
    AVFilterGraph *graph=avfilter_graph_alloc();
    AVFilterContext *src,*filter,*format,*sink;
    AVFrame *in=NULL,*hold=NULL,*out=av_frame_alloc();
    uint32_t input_sum=0;
    Pictures p={0};
    int n=0,rc=1;
    if (!graph || !out || fesetround(mode)) goto done;
    graph->nb_threads=1;
    if (avfilter_graph_create_filter(&src,avfilter_get_by_name("abuffer"),NULL,
                                     "sample_fmt=s16:sample_rate=11025:channel_layout=stereo:time_base=1/90000",NULL,graph)<0 ||
        avfilter_graph_create_filter(&filter,avfilter_get_by_name(name),NULL,opts,NULL,graph)<0 ||
        avfilter_graph_create_filter(&format,avfilter_get_by_name("format"),NULL,gray ? "pix_fmts=gray" : "pix_fmts=rgba",NULL,graph)<0 ||
        avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),NULL,NULL,NULL,graph)<0 ||
        avfilter_link(src,0,filter,0)<0 || avfilter_link(filter,0,format,0)<0 || avfilter_link(format,0,sink,0)<0 ||
        avfilter_graph_config(graph,NULL)<0) goto done;
    printf("case %d %d %d\n",mode,single,gray);
    for (size_t j=0;j<sizeof(sizes)/sizeof(*sizes);j++) {
        if (!(in=av_frame_alloc())) goto done;
        in->format=AV_SAMPLE_FMT_S16;
        in->sample_rate=11025;
        in->nb_samples=sizes[j];
        av_channel_layout_default(&in->ch_layout,2);
        in->pts=433+av_rescale_q(n,(AVRational){1,11025},(AVRational){1,90000})+(j>3 ? 93 : 0);
        if (av_frame_get_buffer(in,0)<0) goto done;
        for (int k=0;k<in->nb_samples*2;k++) {
            int v=((k+n)*517+31)%65536-32768;
            if ((k+n)%11==0) v=INT16_MIN;
            ((int16_t *)in->data[0])[k]=v;
        }
        if (j==1) {
            if (!(hold=av_frame_clone(in))) goto done;
            input_sum=av_adler32_update(1,hold->data[0],hold->nb_samples*4);
        }
        if (av_buffersrc_write_frame(src,in)<0 || pull(sink,out,&p,0)) goto done;
        n+=in->nb_samples;
        av_frame_free(&in);
        if (single && p.n) goto done;
    }
    if (av_buffersrc_write_frame(src,NULL)<0 || pull(sink,out,&p,1) || !p.n || (single && p.n!=1)) goto done;
    if (input_sum!=av_adler32_update(1,hold->data[0],hold->nb_samples*4)) goto done;
    printf("input references at EOF %d\n",av_buffer_get_ref_count(hold->buf[0]));
    avfilter_graph_free(&graph);
    if (av_buffer_get_ref_count(hold->buf[0])!=1 || p.first!=checksum(p.held)) goto done;
    rc=0;
done:
    if (rc) fprintf(stderr,"%s, mode %d, gray %d: %d samples, %d images\n",name,mode,gray,n,p.n);
    av_frame_free(&in);
    av_frame_free(&out);
    av_frame_free(&hold);
    av_frame_free(&p.held);
    avfilter_graph_free(&graph);
    return rc;
}

int main(void)
{
    int modes[]={FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    av_log_set_level(AV_LOG_ERROR);
    for (size_t m=0;m<sizeof(modes)/sizeof(*modes);m++)
        for (int single=0;single<2;single++)
            for (int gray=0;gray<2;gray++)
                if (run(modes[m],single,gray)) return 1;
    return 0;
}
