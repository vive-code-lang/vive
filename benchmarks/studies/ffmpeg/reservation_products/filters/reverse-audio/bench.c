/* Time the registered areverse callback with real FFmpeg-owned audio frames. */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"
#include "libavutil/frame.h"
#include "libavutil/samplefmt.h"

static uint64_t now(void)
{
    struct timespec t;
    assert(!clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t));
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static uint8_t byte_at(unsigned frame, unsigned plane, unsigned index)
{
    return (frame * 37 + plane * 17 + index * 5 + index / 11) & 255;
}

int main(int argc, char **argv)
{
    assert(argc == 7);
    enum AVSampleFormat fmt = av_get_sample_fmt(argv[1]);
    unsigned channels = atoi(argv[2]), samples = atoi(argv[3]), frames = atoi(argv[4]);
    unsigned rounds = atoi(argv[5]), seed = atoi(argv[6]);
    int planar = av_sample_fmt_is_planar(fmt);
    unsigned planes = planar ? channels : 1;
    unsigned width = av_get_bytes_per_sample(fmt) * (planar ? 1 : channels);
    assert(width && samples && frames && channels);
    AVFrame **sources = calloc(frames,sizeof(*sources));
    AVFrame **outputs = calloc(frames,sizeof(*outputs));
    av_log_set_level(AV_LOG_ERROR);
    for (unsigned round = 0; round < rounds; round++) {
        AVFilterGraph *graph = avfilter_graph_alloc();
        AVFilterContext *src, *reverse, *sink;
        AVChannelLayout layout;
        char name[64], params[256];
        av_channel_layout_default(&layout,channels);
        av_channel_layout_describe(&layout,name,sizeof(name));
        snprintf(params,sizeof(params),"time_base=1/48000:sample_rate=48000:sample_fmt=%s:channel_layout=%s",argv[1],name);
        graph->nb_threads = 1;
        assert(avfilter_graph_create_filter(&src,avfilter_get_by_name("abuffer"),"in",params,NULL,graph) == 0);
        assert(avfilter_graph_create_filter(&reverse,avfilter_get_by_name("areverse"),"reverse",NULL,NULL,graph) == 0);
        assert(avfilter_graph_create_filter(&sink,avfilter_get_by_name("abuffersink"),"out",NULL,NULL,graph) == 0);
        assert(avfilter_link(src,0,reverse,0) == 0 && avfilter_link(reverse,0,sink,0) == 0);
        assert(avfilter_graph_config(graph,NULL) == 0);
        for (unsigned i = 0; i < frames; i++) {
            AVFrame *f = sources[i] = av_frame_alloc();
            outputs[i] = av_frame_alloc();
            assert(f && outputs[i]);
            f->format=fmt; f->sample_rate=48000; f->nb_samples=samples; f->pts=(int64_t)i*samples;
            assert(av_channel_layout_copy(&f->ch_layout,&layout) == 0 && av_frame_get_buffer(f,32) == 0);
            for (unsigned p = 0; p < planes; p++)
                for (unsigned k = 0; k < width*samples; k++)
                    f->extended_data[p][k] = byte_at(i+seed,p,k);
        }
        uint64_t start = now();
        for (unsigned i = 0; i < frames; i++)
            assert(av_buffersrc_add_frame_flags(src,sources[i],AV_BUFFERSRC_FLAG_PUSH) == 0);
        assert(av_buffersrc_close(src,(int64_t)frames*samples,0) == 0);
        uint64_t feed = now();
        for (unsigned i = 0; i < frames; i++)
            assert(av_buffersink_get_frame(sink,outputs[i]) == 0);
        uint64_t end = now();
        for (unsigned i = 0; i < frames; i++) {
            AVFrame *f=outputs[i];
            assert(f->pts == (int64_t)i*samples && f->nb_samples == (int)samples);
            for (unsigned p = 0; p < planes; p++) {
                for (unsigned j = 0; j < samples; j += samples/5+1)
                    for (unsigned k = 0; k < width; k++)
                        assert(f->extended_data[p][j*width+k] ==
                               byte_at(seed+frames-1-i,p,(samples-1-j)*width+k));
                assert(f->extended_data[p][width*samples-1] == byte_at(seed+frames-1-i,p,width-1));
#ifdef VIVE_FILTER_PROOF
                if (p == 0) fwrite(&f->pts,sizeof(f->pts),1,stdout);
                fwrite(f->extended_data[p],width*samples,1,stdout);
#endif
            }
            av_frame_free(&outputs[i]);
            av_frame_free(&sources[i]);
        }
        avfilter_graph_free(&graph);
        av_channel_layout_uninit(&layout);
#ifndef VIVE_FILTER_PROOF
        printf("%" PRIu64 " %" PRIu64 "\n",feed-start,end-feed);
#endif
    }
    free(sources);
    free(outputs);
    return 0;
}
