#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/dict.h"
#include "libavutil/log.h"
#include "libavutil/samplefmt.h"

static uint64_t now(void)
{
    struct timespec tp;
    clock_gettime(CLOCK_MONOTONIC_RAW,&tp);
    return (uint64_t)tp.tv_sec * 1000000000 + tp.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 7) return 2;
    int n=atoi(argv[1]), channels=atoi(argv[3]), mono=atoi(argv[4]), loops=atoi(argv[5]);
    enum AVSampleFormat fmt=av_get_sample_fmt(argv[2]);
    int planar=av_sample_fmt_is_planar(fmt);
    const char *layout=channels==2?"stereo":"FL+FR+FC+LFE+BL+BR+FLC+FRC+BC+SL";
    float wave[8192];
    FILE *fp=fopen(argv[6],"rb");
    if (!fp || fread(wave,sizeof(*wave),8192,fp)!=8192) return 3;
    fclose(fp);
    av_log_set_level(AV_LOG_ERROR);
    AVFilterGraph *g=avfilter_graph_alloc();
    AVFilterContext *source,*detector,*sink;
    g->nb_threads=1;
    char opts[256], detection[64];
    snprintf(opts,sizeof(opts),"sample_rate=48000:time_base=1/48000:sample_fmt=%s:channel_layout=%s",argv[2],layout);
    snprintf(detection,sizeof(detection),"mono=%d:n=0.001:d=0.000125",mono);
    if (avfilter_graph_create_filter(&source,avfilter_get_by_name("abuffer"),"a",opts,NULL,g)<0 ||
        avfilter_graph_create_filter(&detector,avfilter_get_by_name("silencedetect"),"detect",detection,NULL,g)<0 ||
        avfilter_graph_create_filter(&sink,avfilter_get_by_name("abuffersink"),"b",NULL,NULL,g)<0 ||
        avfilter_link(source,0,detector,0)<0 || avfilter_link(detector,0,sink,0)<0 || avfilter_graph_config(g,NULL)<0)
        return 4;
    AVFrame *in=av_frame_alloc(), *out=av_frame_alloc();
    in->format=fmt; in->nb_samples=n; in->sample_rate=48000;
    av_channel_layout_from_string(&in->ch_layout,layout);
    if (av_frame_get_buffer(in,0)<0) return 5;
    for (int i=0;i<n;i++)
        for (int c=0;c<channels;c++) {
            float v=i>=n/3 && i<2*n/3 ? 0 : wave[(2*i+c)%8192];
            int at=planar?i:i*channels+c;
            uint8_t *plane=in->extended_data[planar?c:0];
            if (av_get_packed_sample_fmt(fmt)==AV_SAMPLE_FMT_S16)
                ((int16_t*)plane)[at]=(int16_t)(v*32767);
            else
                ((float*)plane)[at]=v;
        }
    int64_t total=0,pts=0;
    for (int group=0;group<5;group++) {
        uint64_t start=now();
        for (int i=0;i<loops;i++) {
            in->pts=pts;
            if (av_buffersrc_add_frame_flags(source,in,AV_BUFFERSRC_FLAG_KEEP_REF)<0 ||
                av_buffersink_get_frame(sink,out)<0 || out->extended_data[0]!=in->extended_data[0]) return 6;
#ifdef VIVE_FILTER_PROOF
            uint32_t count = av_dict_count(out->metadata);
            fwrite(&count, sizeof(count), 1, stdout);
            const AVDictionaryEntry *entry = NULL;
            while ((entry = av_dict_iterate(out->metadata, entry))) {
                fwrite(entry->key, 1, strlen(entry->key) + 1, stdout);
                fwrite(entry->value, 1, strlen(entry->value) + 1, stdout);
            }
            int planes = planar ? channels : 1;
            size_t bytes = (size_t)n * av_get_bytes_per_sample(fmt) * (planar ? 1 : channels);
            for (int plane = 0; plane < planes; plane++) {
                if (memcmp(in->extended_data[plane], out->extended_data[plane], bytes)) return 7;
                fwrite(out->extended_data[plane], 1, bytes, stdout);
            }
#endif
            total+=out->nb_samples+av_dict_count(out->metadata);
            pts+=n;
            av_frame_unref(out);
        }
#ifndef VIVE_FILTER_PROOF
        printf("%"PRIu64" %"PRId64"\n",now()-start,total);
#endif
    }
    av_frame_free(&out); av_frame_free(&in); avfilter_graph_free(&g);
    return 0;
}
