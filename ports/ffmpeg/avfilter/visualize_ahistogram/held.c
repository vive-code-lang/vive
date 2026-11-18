/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/adler32.h"
#include "libavutil/intfloat.h"

typedef struct Scenario {
    const char *name, *layout, *options;
    int channels, width, height;
} Scenario;

static const Scenario cases[] = {
    {"mono-saturated","mono","dmode=separate:ascale=lin:hmode=abs:scale=lin:acount=0:rheight=0.37",1,37,19},
    {"stereo-history","stereo","dmode=separate:ascale=log:hmode=sign:scale=log:acount=2:slide=scroll:rheight=0.49",2,38,23},
    {"surround","5.1","dmode=separate:ascale=log:hmode=abs:scale=cbrt:acount=-1:rheight=0.6",6,41,17},
    {"merged","stereo","dmode=single:ascale=lin:hmode=sign:scale=sqrt:acount=1:rheight=0",2,29,13},
    {"reverse-log","mono","dmode=single:ascale=log:hmode=sign:scale=rlog:acount=3:rheight=1",1,31,25},
};

typedef struct Held {
    AVFrame *picture, *input;
    uint32_t picture_sums[4], input_sums[6];
    int frames;
} Held;

static uint32_t plane_sum(const AVFrame *frame,int plane)
{
    uint32_t sum=1;
    for (int row=0;row<frame->height;row++)
        sum=av_adler32_update(sum,frame->data[plane]+(size_t)row*frame->linesize[plane],frame->width);
    return sum;
}

static int drain(AVFilterContext *sink, AVFrame *out, Held *h, const Scenario *c, int mode, int eof)
{
    int ret;
    while ((ret=av_buffersink_get_frame(sink,out))>=0) {
        if (out->format!=AV_PIX_FMT_YUVA444P || out->width!=c->width || out->height!=c->height)
            return 1;
        printf("%s %d %d %"PRId64" %"PRId64" %d %d\n",
               c->name,mode,h->frames,out->pts,out->duration,out->width,out->height);
        for (int p=0;p<4;p++) {
            if (h->picture && (h->picture->data[p]==out->data[p] ||
                               plane_sum(h->picture,p)!=h->picture_sums[p])) return 1;
            for (int y=0;y<out->height;y++)
                fwrite(out->data[p]+(size_t)y*out->linesize[p],1,out->width,stdout);
        }
        if (!h->picture) {
            if (!(h->picture=av_frame_clone(out))) return 1;
            for (int p=0;p<4;p++) h->picture_sums[p]=plane_sum(out,p);
        }
        h->frames++;
        av_frame_unref(out);
    }
    return ret!=(eof?AVERROR_EOF:AVERROR(EAGAIN));
}

static uint32_t amplitude(const Scenario *c,int n,int ch)
{
    if (!strcmp(c->name,"mono-saturated") && (n/100)%3!=1) return 0x3f800000;
    if (!strcmp(c->name,"stereo-history")) {
        /* The first channel's full-scale signed-log bin lands at the start of
         * the second channel. Keep the last channel inside its allocation. */
        if (!ch && n%11==0) return 0x3f800000;
        if (ch && n%7==0) return 0xbef00000;
    }
    if (n%37==11) return 0x7f800109;
    if (n%29==14) return 0xffc00173;
    if (n%31==0) return 0x80000000;
    if (n%23==2) return 1;
    int signed_step=((n*(13+3*ch)+ch*29)%113)-56;
    return av_float2int(signed_step * (n/100%3==0?0x1p-14f:0x1p-6f));
}

static int run(const Scenario *c,int rounding)
{
    static const int chunks[]={100,37,197,61,102,83,169,37,101};
    AVFilterGraph *g=avfilter_graph_alloc();
    AVFilterContext *src,*filter,*sink;
    AVFrame *in=NULL,*out=av_frame_alloc();
    Held held={0};
    char srcopts[160],opts[256];
    int n=0,rc=1;
    if (!g||!out||fesetround(rounding)) goto done;
    g->nb_threads=1;
    snprintf(srcopts,sizeof(srcopts),"sample_fmt=fltp:sample_rate=8000:channel_layout=%s:time_base=1/90000",c->layout);
    snprintf(opts,sizeof(opts),"rate=80:size=%dx%d:%s",c->width,c->height,c->options);
    if (avfilter_graph_create_filter(&src,avfilter_get_by_name("abuffer"),NULL,srcopts,NULL,g)<0 ||
        avfilter_graph_create_filter(&filter,avfilter_get_by_name("ahistogram"),NULL,opts,NULL,g)<0 ||
        avfilter_graph_create_filter(&sink,avfilter_get_by_name("buffersink"),NULL,NULL,NULL,g)<0 ||
        avfilter_link(src,0,filter,0)<0||avfilter_link(filter,0,sink,0)<0||avfilter_graph_config(g,NULL)<0)
        goto done;
    for (size_t k=0;k<sizeof(chunks)/sizeof(*chunks);k++) {
        if (!(in=av_frame_alloc())) goto done;
        in->format=AV_SAMPLE_FMT_FLTP;
        in->sample_rate=8000;
        in->nb_samples=chunks[k];
        in->pts=251+av_rescale(n,90000,8000)+(k>=4?1177:0);
        if (av_channel_layout_from_string(&in->ch_layout,c->layout)<0||av_frame_get_buffer(in,0)<0) goto done;
        for (int ch=0;ch<c->channels;ch++) {
            float *p=(float*)in->extended_data[ch];
            for (int i=0;i<chunks[k];i++) p[i]=av_int2float(amplitude(c,n+i,ch));
        }
        if (!k) {
            if (!(held.input=av_frame_clone(in))) goto done;
            for (int ch=0;ch<c->channels;ch++)
                held.input_sums[ch]=av_adler32_update(1,in->extended_data[ch],chunks[k]*sizeof(float));
        }
        if (av_buffersrc_write_frame(src,in)<0||drain(sink,out,&held,c,rounding,0)) goto done;
        n+=chunks[k];
        av_frame_free(&in);
    }
    if (av_buffersrc_write_frame(src,NULL)<0||drain(sink,out,&held,c,rounding,1)||held.frames!=(n+99)/100)
        goto done;
    avfilter_graph_free(&g);
    for (int p=0;p<4;p++)
        if (plane_sum(held.picture,p)!=held.picture_sums[p]) goto done;
    for (int ch=0;ch<c->channels;ch++)
        if (av_adler32_update(1,held.input->extended_data[ch],held.input->nb_samples*sizeof(float))!=held.input_sums[ch])
            goto done;
    rc=0;
done:
    if (rc) fprintf(stderr,"histogram %s mode %d, samples=%d frames=%d\n",c->name,rounding,n,held.frames);
    avfilter_graph_free(&g);
    av_frame_free(&held.input); av_frame_free(&held.picture);
    av_frame_free(&in); av_frame_free(&out);
    return rc;
}

int main(void)
{
    const int modes[]={FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    av_log_set_level(AV_LOG_ERROR);
    for (size_t m=0;m<sizeof(modes)/sizeof(*modes);m++)
        for (size_t i=0;i<sizeof(cases)/sizeof(*cases);i++)
            if (run(&cases[i],modes[m])) return 1;
    return 0;
}
