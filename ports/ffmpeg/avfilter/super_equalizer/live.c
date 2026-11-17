/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"

enum { count = 8191 };
static void exercise(int mode)
{
    av_assert0(fesetround(mode) == 0);
    AVFilterGraph *g = avfilter_graph_alloc();
    AVFilterContext *src, *eq, *sink;
    AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
    av_assert0(g && in && out);
    g->nb_threads = 1;
    av_assert0(avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), NULL,
                "sample_rate=44100:time_base=1/44100:sample_fmt=fltp:channel_layout=stereo", NULL, g) >= 0);
    av_assert0(avfilter_graph_create_filter(&eq, avfilter_get_by_name("superequalizer"), NULL,
                "1b=0:3b=3.125:4b=7.75:7b=.45:11b=17.5:18b=.125", NULL, g) >= 0);
    av_assert0(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), NULL, NULL, NULL, g) >= 0);
    av_assert0(avfilter_link(src,0,eq,0) >= 0 && avfilter_link(eq,0,sink,0) >= 0 && avfilter_graph_config(g,NULL) >= 0);
    in->format = AV_SAMPLE_FMT_FLTP;
    in->sample_rate = 44100;
    in->nb_samples = count;
    in->pts = 317;
    in->duration = count;
    av_channel_layout_default(&in->ch_layout, 2);
    av_assert0(av_frame_get_buffer(in, 0) >= 0 && av_dict_set(&in->metadata,"input-marker","held",0) == 0);
    const uint32_t values[] = { 0x3eaaaaab,0xbf800001,1,0x80000000,0x3f6e5d43,0xbd195870 };
    for (int ch = 0; ch < 2; ch++)
        for (int i = 0; i < count; i++)
            memcpy(in->extended_data[ch] + 4*i,&values[(i*5+ch)%6],4);
    av_assert0(av_buffersrc_write_frame(src,in) >= 0 && av_buffersink_get_frame(sink,out) >= 0);
    av_assert0(in->pts == out->pts && out->nb_samples == count && in->data[0] != out->data[0]);
    av_assert0(av_dict_get(out->metadata,"input-marker",NULL,0) == NULL);
    for (int ch = 0; ch < 2; ch++) {
        for (int i = 0; i < count; i++)
            av_assert0(!memcmp(in->extended_data[ch] + 4*i, &values[(i*5+ch)%6],4));
        av_assert0(fwrite(out->extended_data[ch],4,count,stdout) == count);
    }
    av_frame_free(&out);
    av_frame_free(&in);
    avfilter_graph_free(&g);
    av_assert0(fesetround(FE_TONEAREST) == 0);
}

int main(void)
{
    const int modes[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    for (int i = 0; i < 4; i++)
        exercise(modes[i]);
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *eq = avfilter_graph_alloc_filter(graph,avfilter_get_by_name("superequalizer"),"oom");
    av_assert0(eq);
    av_max_alloc(8192);
    int status = avfilter_init_str(eq, NULL);
    av_max_alloc(SIZE_MAX);
    av_assert0(status == AVERROR(ENOMEM));
    avfilter_graph_free(&graph);
}
