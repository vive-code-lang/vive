#ifdef VIVE_FILTER_PROOF
#include "frame_proof.h"
#endif
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <valgrind/callgrind.h>
#include "libavutil/mem.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"

static uint64_t nanoseconds(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static int allocate(AVFrame *in, const AVChannelLayout *layout, int samples, int shared)
{
    int n = layout->nb_channels, bytes = samples * 2;
    if (av_channel_layout_copy(&in->ch_layout, layout) < 0) return -1;
    in->format = AV_SAMPLE_FMT_S16P; in->nb_samples = samples; in->sample_rate = 48000;
    in->duration = samples; in->linesize[0] = bytes;
    if (n > AV_NUM_DATA_POINTERS) {
        in->extended_data = av_calloc(n, sizeof(*in->extended_data));
        if (!in->extended_data) return -1;
        if (!shared) {
            in->nb_extended_buf = n - AV_NUM_DATA_POINTERS;
            in->extended_buf = av_calloc(in->nb_extended_buf, sizeof(*in->extended_buf));
            if (!in->extended_buf) return -1;
        }
    }
    for (int c = 0; c < n; c++) {
        AVBufferRef *owner;
        if (!shared || !c) {
            owner = av_buffer_alloc(shared ? bytes * n : bytes);
            if (!owner) return -1;
            if (c < AV_NUM_DATA_POINTERS) in->buf[c] = owner;
            else in->extended_buf[c-AV_NUM_DATA_POINTERS] = owner;
        } else owner = in->buf[0];
        in->extended_data[c] = owner->data + (shared ? bytes*c : 0);
        if (c < AV_NUM_DATA_POINTERS) in->data[c] = in->extended_data[c];
    }
    return 0;
}

int main(int argc, char **argv)
{
    if (argc != 6) return 2;
    int samples = atoi(argv[1]), shared = atoi(argv[4]), events = atoi(argv[5]);
    AVChannelLayout layout = {0};
    if (av_channel_layout_from_string(&layout, argv[2]) < 0) return 3;
    AVFilterGraph *graph = avfilter_graph_alloc(); graph->nb_threads = 1;
    AVFilterContext *src, *split, *sinks[16];
    char opts[256];
    snprintf(opts,sizeof(opts),"sample_rate=48000:sample_fmt=s16p:time_base=1/48000:channel_layout=%s",argv[2]);
    if (avfilter_graph_create_filter(&src,avfilter_get_by_name("abuffer"),"src",opts,NULL,graph)<0) return 4;
    snprintf(opts,sizeof(opts),"channel_layout=%s:channels=%s",argv[2],argv[3]);
    if (avfilter_graph_create_filter(&split,avfilter_get_by_name("channelsplit"),"split",opts,NULL,graph)<0 || avfilter_link(src,0,split,0)<0) return 5;
    for (int j=0;j<split->nb_outputs;j++) {
        const char *name=avfilter_pad_get_name(split->output_pads,j);
        if (avfilter_graph_create_filter(&sinks[j],avfilter_get_by_name("abuffersink"),name,NULL,NULL,graph)<0 ||
            avfilter_link(split,j,sinks[j],0)<0) return 6;
    }
    if (avfilter_graph_config(graph,NULL)<0) return 7;
    AVFrame *input=av_frame_alloc(), *out[16];
    for (int j=0;j<split->nb_outputs;j++) out[j]=av_frame_alloc();
    uint64_t sum=0, elapsed=0;
    int groups=events?2:11, iterations=events?8:64, bytes=2*samples;
    for (int iter=0;iter<groups*iterations;iter++) {
        if (allocate(input,&layout,samples,shared)<0) return 8;
        input->pts=(int64_t)iter*samples;
        for (int c=0;c<layout.nb_channels;c++)
            for (int k=0;k<bytes;k++) input->extended_data[c][k]=(13*iter+47*c+53*k) & 255;
        if (av_buffersrc_add_frame_flags(src,input,0)<0) return 9;
        if (events && iter>=iterations) CALLGRIND_TOGGLE_COLLECT;
#ifndef VIVE_INSTRUCTIONS_ONLY
        uint64_t start=nanoseconds();
#endif
        for (int j=0;j<split->nb_outputs;j++)
            if (av_buffersink_get_frame(sinks[j],out[j])<0 || out[j]->nb_samples!=samples) return 10;
#ifndef VIVE_INSTRUCTIONS_ONLY
        elapsed+=nanoseconds()-start;
#endif
        if (events && iter>=iterations) CALLGRIND_TOGGLE_COLLECT;
        for (int j=0;j<split->nb_outputs;j++) {
            for (int k=0;k<bytes;k++) sum+=out[j]->extended_data[0][k];
#ifdef VIVE_FILTER_PROOF
            write_frame(out[j]);
#endif
            av_frame_unref(out[j]);
        }
        if ((iter+1)%iterations == 0) {
#ifndef VIVE_FILTER_PROOF
            printf("%"PRIu64" %"PRIu64"\n",elapsed,sum);
#endif
            elapsed=0;
        }
    }
    for (int j=0;j<split->nb_outputs;j++) av_frame_free(&out[j]);
    av_frame_free(&input); av_channel_layout_uninit(&layout); avfilter_graph_free(&graph);
    return 0;
}
