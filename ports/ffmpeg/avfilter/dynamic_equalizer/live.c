/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/intfloat.h"

static int run_graph(int round, int mode, int exceptional, int width)
{
    static const int counts[] = {13,37,1,117,311,17,41,83};
    static const char *const auto_options[] = {"disabled","on","off","adaptive","adaptive","disabled","on","off"};
    static const uint32_t tails32[] = {0x80000000,0x7fc00351,0x7f800000,0xffc00713};
    static const uint64_t tails64[] = {0x8000000000000000ULL,0x7ff8000000000351ULL,0x7ff0000000000000ULL,0xfff8000000000713ULL};
    AVFilterGraph *g = avfilter_graph_alloc();
    AVFilterContext *source, *eq, *sink;
    AVFrame *input = av_frame_alloc(), *output = av_frame_alloc();
    enum AVSampleFormat fmt = width == 4 ? AV_SAMPLE_FMT_FLTP : AV_SAMPLE_FMT_DBLP;
    const int rate = 251;
    char options[256];
    int pos = 0, rc = -1;
    g->nb_threads = 1;
    snprintf(options,sizeof(options),"time_base=1/%d:sample_rate=%d:sample_fmt=%s:channel_layout=stereo",rate,rate,av_get_sample_fmt_name(fmt));
    if (avfilter_graph_create_filter(&source,avfilter_get_by_name("abuffer"),"input",options,NULL,g) < 0)
        goto done;
    snprintf(options,sizeof(options),"threshold=.17:dfrequency=17.25:tfrequency=53.75:dqfactor=.81:tqfactor=1.23:mode=%d:ratio=1.7:range=19:attack=13:release=27", mode);
    if (avfilter_graph_create_filter(&eq,avfilter_get_by_name("adynamicequalizer"),"eq",options,NULL,g) < 0 ||
        avfilter_graph_create_filter(&sink,avfilter_get_by_name("abuffersink"),"output",NULL,NULL,g) < 0 ||
        avfilter_link(source,0,eq,0) < 0 || avfilter_link(eq,0,sink,0) < 0 || avfilter_graph_config(g,NULL) < 0)
        goto done;
    for (unsigned frame = 0; frame < sizeof(counts)/sizeof(counts[0]); frame++) {
        int held = !(frame&1), n = counts[frame];
        int64_t pts = -51 + pos;
        char type[8];
        snprintf(type,sizeof(type),"%d",(int)(frame%4));
        if (avfilter_process_command(eq,"auto",auto_options[frame],NULL,0,0) < 0 ||
            avfilter_process_command(eq,"dftype",type,NULL,0,0) < 0)
            goto done;
        snprintf(type,sizeof(type),"%d",(int)(frame%3));
        if (avfilter_process_command(eq,"tftype",type,NULL,0,0) < 0)
            goto done;
        input->format=fmt; input->sample_rate=rate; input->nb_samples=n; input->pts=pts;
        av_channel_layout_default(&input->ch_layout,2);
        if (av_frame_get_buffer(input,0) < 0 || av_dict_set(&input->metadata,"retained","yes",0) < 0)
            goto done;
        uint8_t *plane[] = {input->data[0],input->data[1]};
        for (int ch = 0; ch < 2; ch++)
            for (int i = 0; i < n; i++) {
                int k=pos+i, tag=(k+31*ch)%53;
                double v=((k*19+7*ch)%81-40) * (k%3==1 ? .03125 : .001953125);
                if (width==4) {
                    uint32_t bits=exceptional && tag<4 ? tails32[tag] : av_float2int((float)v);
                    memcpy(plane[ch]+i*width,&bits,width);
                } else {
                    uint64_t bits=exceptional && tag<4 ? tails64[tag] : av_double2int(v);
                    memcpy(plane[ch]+i*width,&bits,width);
                }
            }
        if (av_buffersrc_add_frame_flags(source,input,held ? AV_BUFFERSRC_FLAG_KEEP_REF : 0) < 0 ||
            av_buffersink_get_frame(sink,output) < 0)
            goto done;
        uint32_t row[] = {round, mode+1, exceptional, width, frame, n};
        const AVDictionaryEntry *tag=av_dict_get(output->metadata,"retained",NULL,0);
        if (output->pts!=pts || output->format!=fmt || output->nb_samples!=n || !tag ||
            strcmp(tag->value,"yes") || fwrite(row,sizeof(row),1,stdout)!=1)
            goto done;
        for (int ch=0;ch<2;ch++)
            if ((output->data[ch]==plane[ch])==held || fwrite(output->data[ch],width,n,stdout)!=n)
                goto done;
        av_frame_unref(input); av_frame_unref(output); pos+=n;
    }
    if (av_buffersrc_close(source,pos-51,0)>=0 && av_buffersink_get_frame(sink,output)==AVERROR_EOF)
        rc=0;
done:
    if (rc) fprintf(stderr,"dynamic equalizer round=%d mode=%d exceptional=%d width=%d pos=%d\n",round,mode,exceptional,width,pos);
    av_frame_free(&input); av_frame_free(&output); avfilter_graph_free(&g);
    return rc;
}

int main(void)
{
    static const int rounds[] = {FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    for (int r=0;r<4;r++) {
        if (fesetround(rounds[r])) return 1;
        for (int mode=-1;mode<=3;mode++)
            for (int exceptional=0;exceptional<=1;exceptional++)
                for (int width=4;width<=8;width+=4)
                    if (run_graph(r,mode,exceptional,width)) return 1;
    }
    return 0;
}
