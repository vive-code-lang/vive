/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/adler32.h"
#include "libavutil/intfloat.h"

static uint32_t pixels(const AVFrame *p)
{
    uint32_t sum = 1;
    for (int y=0; y<p->height; y++)
        sum = av_adler32_update(sum, p->data[0] + (size_t)y*p->linesize[0], 4*p->width);
    return sum;
}

static int collect(AVFilterContext *sink, AVFrame *out, AVFrame **held, uint32_t *original, int *rows, int closed)
{
    int status;
    while ((status = av_buffersink_get_frame(sink,out)) >= 0) {
        uint32_t color = pixels(out);
        printf("%d %"PRId64" %"PRId64" %dx%d %08x\n",(*rows)++,out->pts,out->duration,out->width,out->height,color);
        if (!*held) {
            *held = av_frame_clone(out);
            if (!*held) return 1;
            *original = color;
        } else if ((*held)->data[0] == out->data[0] || pixels(*held) != *original) {
            return 1;
        }
        av_frame_unref(out);
    }
    return status != (closed ? AVERROR_EOF : AVERROR(EAGAIN));
}

static int run(int mode, int vertical, int rms)
{
    static const int blocks[] = {11,199,360,51,803,81,347,151,429,119};
    static const uint32_t ieee[] = { 0x7fc02551,0x7f800000,0xffc00109,0x80000000,0x00000001,0xff800000 };
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *src, *meter, *sink;
    AVFrame *in = NULL, *out = av_frame_alloc(), *held = NULL;
    int n=0, rows=0, rc=1;
    uint32_t original=0;
    char opts[192];
    if (!graph || !out || fesetround(mode)) goto done;
    graph->nb_threads=1;
    snprintf(opts,sizeof(opts),"r=87/2:w=133:h=13:b=1:o=%d:m=%d:ds=log:f=.71:p=.35:dm=.075:s=3",vertical,rms);
    if (avfilter_graph_create_filter(&src,avfilter_get_by_name("abuffer"),NULL,
                                     "sample_fmt=fltp:channel_layout=stereo:sample_rate=8000:time_base=1/8000",NULL,graph)<0 ||
        avfilter_graph_create_filter(&meter,avfilter_get_by_name("showvolume"),NULL,opts,NULL,graph)<0 ||
        avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),NULL,NULL,NULL,graph)<0 ||
        avfilter_link(src,0,meter,0)<0 || avfilter_link(meter,0,sink,0)<0 || avfilter_graph_config(graph,NULL)<0)
        goto done;
    printf("case %d %d %d\n",mode,vertical,rms);
    for (size_t k=0; k<sizeof(blocks)/sizeof(*blocks); k++) {
        if (!(in=av_frame_alloc())) goto done;
        in->format=AV_SAMPLE_FMT_FLTP;
        in->nb_samples=blocks[k];
        in->sample_rate=8000;
        av_channel_layout_default(&in->ch_layout,2);
        in->pts=201+n+(k>4 ? 53:0);
        if (av_frame_get_buffer(in,0)<0) goto done;
        for (int ch=0;ch<2;ch++) {
            float *dst=(float *)in->extended_data[ch];
            for (int j=0;j<in->nb_samples;j++)
                dst[j]=((n+j)*(9+3*ch)%141-69)*0x1p-7f;
            if (k==3) {
                for (size_t j=0;j<sizeof(ieee)/sizeof(*ieee);j++)
                    dst[3+j*3]=av_int2float(ieee[(j+ch)%6]);
            }
        }
        const uint32_t sample = av_adler32_update(1,in->data[0],in->nb_samples*sizeof(float));
        if (av_buffersrc_write_frame(src,in)<0 || collect(sink,out,&held,&original,&rows,0) ||
            sample != av_adler32_update(1,in->data[0],in->nb_samples*sizeof(float)))
            goto done;
        n+=in->nb_samples;
        av_frame_free(&in);
    }
    if (av_buffersrc_write_frame(src,NULL)<0 || collect(sink,out,&held,&original,&rows,1) || rows!=(n+183)/184)
        goto done;
    rc=0;
done:
    if (rc) fprintf(stderr,"volume mode=%d orientation=%d RMS=%d frames=%d samples=%d\n",mode,vertical,rms,rows,n);
    av_frame_free(&held);
    av_frame_free(&in);
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    return rc;
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    for (size_t i=0; i<sizeof(modes)/sizeof(*modes); i++)
        for (int vertical=0;vertical<2;vertical++)
            for (int rms=0;rms<2;rms++)
                if (run(modes[i],vertical,rms)) return 1;
    return 0;
}
