/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"
#include "libavutil/adler32.h"
#include "libavutil/intreadwrite.h"

static uint32_t pixels(const AVFrame *p)
{
    uint32_t sum=1;
    for (int y=0;y<p->height;y++)
        sum=av_adler32_update(sum,p->data[0]+(size_t)y*p->linesize[0],(size_t)p->width*4);
    return sum;
}
static int pull(AVFilterContext *sink, AVFrame *out, AVFrame **held, uint32_t *first, int *n, int closed)
{
    int status;
    while ((status=av_buffersink_get_frame(sink,out))>=0) {
        uint32_t sum=pixels(out);
        printf("frame %d %"PRId64" %"PRId64" %08x\n",(*n)++,out->pts,out->duration,sum);
        if (!*held) {
            if (!(*held=av_frame_clone(out))) return 1;
            *first=sum;
        } else if (out->data[0]==(*held)->data[0] || *first!=pixels(*held)) return 1;
        av_frame_unref(out);
    }
    return status!=(closed ? AVERROR_EOF : AVERROR(EAGAIN));
}
static int run(int rounding, enum AVSampleFormat fmt, int exceptional)
{
    static const int blocks[]={31,157,211,37,519,103,619,13};
    const uint32_t patterns[]={0xbf600000,0x7f800000,0x7fc00115,0xff800000,0x4e000000,0x4d800000,0x00000001};
    AVFilterGraph *g=avfilter_graph_alloc();
    AVFilterContext *src,*scope,*sink;
    AVFrame *in=NULL,*out=av_frame_alloc(),*held=NULL;
    char src_opts[128];
    int n=0,received=0,rc=1,width=av_get_bytes_per_sample(fmt);
    uint32_t expected=0;
    if (!g || !out || fesetround(rounding)) goto done;
    g->nb_threads=fmt==AV_SAMPLE_FMT_FLT ? 3 : 1;
    snprintf(src_opts,sizeof(src_opts),"sample_fmt=%s:channel_layout=stereo:sample_rate=8000:time_base=1/8000",
             av_get_sample_fmt_name(fmt));
    const char *opts=exceptional==2 ? "r=8000:s=33x61:mode=lissajous:draw=dot:zoom=.25:mirror=xy:scale=log:swap=0" : exceptional ? "r=87/2:s=47x35:mode=lissajous_xy:draw=dot:zoom=2:swap=0" :
                                  "r=87/2:s=47x35:mode=lissajous:draw=line:zoom=.4:mirror=xy:scale=sqrt";
    if (avfilter_graph_create_filter(&src,avfilter_get_by_name("abuffer"),NULL,src_opts,NULL,g)<0 ||
        avfilter_graph_create_filter(&scope,avfilter_get_by_name("avectorscope"),NULL,opts,NULL,g)<0 ||
        avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),NULL,NULL,NULL,g)<0 ||
        avfilter_link(src,0,scope,0)<0 || avfilter_link(scope,0,sink,0)<0 || avfilter_graph_config(g,NULL)<0)
        goto done;
    printf("case %d %s %d\n",rounding,av_get_sample_fmt_name(fmt),exceptional);
    for (size_t k=0;k<sizeof(blocks)/sizeof(*blocks);k++) {
        if (!(in=av_frame_alloc())) goto done;
        in->format=fmt; in->nb_samples=exceptional==2 ? 1 : blocks[k]; in->sample_rate=8000; in->pts=191+n+(k>3 ? 49:0);
        av_channel_layout_default(&in->ch_layout,2);
        if (av_frame_get_buffer(in,0)<0) goto done;
        for (int i=0;i<2*in->nb_samples;i++) {
            int v=((n+i)*(7+5*(i%2))%251)-121;
            if (fmt==AV_SAMPLE_FMT_S16) ((int16_t *)in->data[0])[i]=v*199;
            else if (exceptional==2) {
                static const uint32_t edges[8][2]={{0x80000000,0},{0xbf800000,0x80000000},{0,1},{0x3f800000,0x80000000},
                    {0xbf7fffff,0x3f000000},{0x3eaaaaab,0xbf800000},{0,0},{0xbf800000,0}};
                AV_WN32(in->data[0]+4*i,edges[k][i]);
            } else if (exceptional && (n+i)%3==0) AV_WN32(in->data[0]+4*i,patterns[(n+i)%7]);
            else ((float *)in->data[0])[i]=(float)v/256;
        }
        uint32_t source=av_adler32_update(1,in->data[0],(size_t)in->nb_samples*2*width);
        if (av_buffersrc_write_frame(src,in)<0 || pull(sink,out,&held,&expected,&received,0) ||
            source!=av_adler32_update(1,in->data[0],(size_t)in->nb_samples*2*width)) goto done;
        n+=in->nb_samples;
        av_frame_free(&in);
        if (!exceptional && k>=1 && k<=6) {
            static const char *keys[]={"draw","mode","scale","rf","mirror","zoom"};
            static const char *vals[]={"aaline","polar","cbrt","249","y",".97"};
            if (avfilter_process_command(scope,keys[k-1],vals[k-1],NULL,0,0)<0) goto done;
        }
    }
    if (av_buffersrc_write_frame(src,NULL)<0 || pull(sink,out,&held,&expected,&received,1) || received!=(exceptional==2 ? n : (n+183)/184))
        goto done;
    rc=0;
done:
    if (rc) fprintf(stderr,"avectorscope %d %s exceptional=%d: %d samples and %d pictures\n",rounding,av_get_sample_fmt_name(fmt),exceptional,n,received);
    av_frame_free(&held); av_frame_free(&in); av_frame_free(&out); avfilter_graph_free(&g);
    return rc;
}
int main(void)
{
    int modes[]={FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    for (size_t m=0;m<sizeof(modes)/sizeof(*modes);m++)
        if (run(modes[m],AV_SAMPLE_FMT_S16,0) || run(modes[m],AV_SAMPLE_FMT_FLT,0) || run(modes[m],AV_SAMPLE_FMT_FLT,1) || run(modes[m],AV_SAMPLE_FMT_FLT,2)) return 1;
    return 0;
}
