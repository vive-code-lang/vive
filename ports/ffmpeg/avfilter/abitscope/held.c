/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"
#include "libavutil/adler32.h"
#include "libavutil/intreadwrite.h"

static uint32_t picture_sum(const AVFrame *out)
{
    uint32_t sum=1;
    for (int y=0;y<out->height;y++)
        sum=av_adler32_update(sum,out->data[0]+(size_t)y*out->linesize[0],4*out->width);
    return sum;
}

static int collect(AVFilterContext *sink, AVFrame *out, AVFrame **held, uint32_t *original, int *n, int closed)
{
    int status;
    while ((status=av_buffersink_get_frame(sink,out))>=0) {
        uint32_t sum=picture_sum(out);
        printf("picture %d %"PRId64" %"PRId64" %08x\n",(*n)++,out->pts,out->duration,sum);
        if (!*held) {
            *held=av_frame_clone(out);
            if (!*held) return 1;
            *original=sum;
        } else if ((*held)->data[0]==out->data[0] || picture_sum(*held)!=*original) return 1;
        av_frame_unref(out);
    }
    return status!=(closed ? AVERROR_EOF : AVERROR(EAGAIN));
}

static int run(int mode, enum AVSampleFormat fmt, int trace)
{
    const int blocks[]={17,113,351,49,723,1,227,97};
    static const uint64_t ieee[]={UINT64_C(0xfff8000000000015),UINT64_C(0x7ff0000000000000),
                                  UINT64_C(0xff80000a),UINT64_C(0x7fc0000a),UINT64_C(0x8000000000000000),1};
    AVFilterGraph *g=avfilter_graph_alloc();
    AVFilterContext *src,*meter,*sink;
    AVFrame *in=NULL,*out=av_frame_alloc(),*held=NULL;
    uint32_t prior=0;
    int samples=0, n=0, rc=1, bytes=av_get_bytes_per_sample(fmt);
    char input[128],opts[128];
    if (!g || !out || fesetround(mode)) goto done;
    g->nb_threads=1;
    snprintf(input,sizeof(input),"sample_fmt=%s:sample_rate=8000:channel_layout=stereo:time_base=1/8000",av_get_sample_fmt_name(fmt));
    snprintf(opts,sizeof(opts),"s=139x%d:r=87/2:m=%s:colors=orange|navy@0.7",trace ? 3:197,trace ? "trace":"bars");
    if (avfilter_graph_create_filter(&src,avfilter_get_by_name("abuffer"),NULL,input,NULL,g)<0 ||
        avfilter_graph_create_filter(&meter,avfilter_get_by_name("abitscope"),NULL,opts,NULL,g)<0 ||
        avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),NULL,NULL,NULL,g)<0 ||
        avfilter_link(src,0,meter,0)<0 || avfilter_link(meter,0,sink,0)<0 || avfilter_graph_config(g,NULL)<0)
        goto done;
    printf("case %d %s %d\n",mode,av_get_sample_fmt_name(fmt),trace);
    for (size_t k=0;k<sizeof(blocks)/sizeof(*blocks);k++) {
        if (!(in=av_frame_alloc())) goto done;
        in->nb_samples=blocks[k];
        in->sample_rate=8000;
        in->format=fmt;
        in->pts=57+samples+(k>3 ? 71:0);
        av_channel_layout_default(&in->ch_layout,2);
        if (av_frame_get_buffer(in,0)<0) goto done;
        for (int ch=0;ch<2;ch++) {
            for (int j=0;j<in->nb_samples;j++) {
                uint64_t v=(UINT64_C(0xd942d67ea83f79c3)*(samples+j+ch*31)) ^ (UINT64_C(1)<<((j+ch)%64));
                uint8_t *at=in->extended_data[ch]+(size_t)j*bytes;
                if ((samples+j)%5==0) v=ieee[(j+ch)%6];
                if (bytes==1) *at=v;
                else if (bytes==2) AV_WN16(at,v);
                else if (bytes==4) AV_WN32(at,v);
                else AV_WN64(at,v);
            }
        }
        uint32_t previous=av_adler32_update(1,in->data[0],(size_t)in->nb_samples*bytes);
        if (av_buffersrc_write_frame(src,in)<0 || collect(sink,out,&held,&prior,&n,0) ||
            previous!=av_adler32_update(1,in->data[0],(size_t)in->nb_samples*bytes))
            goto done;
        samples+=in->nb_samples;
        av_frame_free(&in);
    }
    if (av_buffersrc_write_frame(src,NULL)<0 || collect(sink,out,&held,&prior,&n,1) || n!=(samples+183)/184)
        goto done;
    rc=0;
done:
    if (rc) fprintf(stderr,"abitscope mode %d %s trace %d: %d samples, %d images\n",mode,av_get_sample_fmt_name(fmt),trace,samples,n);
    av_frame_free(&held);
    av_frame_free(&in);
    av_frame_free(&out);
    avfilter_graph_free(&g);
    return rc;
}

int main(void)
{
    const int modes[]={FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    const enum AVSampleFormat formats[]={AV_SAMPLE_FMT_U8P,AV_SAMPLE_FMT_S16P,AV_SAMPLE_FMT_S32P,
                                         AV_SAMPLE_FMT_S64P,AV_SAMPLE_FMT_FLTP,AV_SAMPLE_FMT_DBLP};
    for (size_t m=0;m<sizeof(modes)/sizeof(*modes);m++)
        for (size_t f=0;f<sizeof(formats)/sizeof(*formats);f++)
            for (int trace=0;trace<2;trace++)
                if (run(modes[m],formats[f],trace)) return 1;
    return 0;
}
