/* Run one real abuffer -> volume -> abuffersink graph. Prepare each input
 * frame before timing so owned and shared cases receive the same fresh PCM. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <libavfilter/avfilter.h>
#include <libavfilter/buffersink.h>
#include <libavfilter/buffersrc.h>
#include <libavutil/dict.h>
#include <libavutil/error.h>
#include <libavutil/intreadwrite.h>
#include <libavutil/samplefmt.h>

static void fail(const char *message) { fprintf(stderr, "%s\n", message); exit(1); }
static void check(int error) {
    if (error < 0) { char text[AV_ERROR_MAX_STRING_SIZE]; av_strerror(error, text, sizeof text); fail(text); }
}
static uint64_t now(void) {
    struct timespec t; if (clock_gettime(CLOCK_MONOTONIC, &t)) fail("clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

struct workload {
    AVFilterGraph *graph;
    AVFilterContext *source, *sink;
    AVChannelLayout layout;
    enum AVSampleFormat format;
    int channels, size, shared, packets;
    AVFrame *output;
};

static void configure(struct workload *w, const char *format, int gain) {
    w->graph = avfilter_graph_alloc(); w->output = av_frame_alloc();
    if (!w->graph || !w->output) fail("graph allocation");
    w->graph->nb_threads = 1;
    w->format = av_get_sample_fmt(format);
    if (w->format != AV_SAMPLE_FMT_S16 && w->format != AV_SAMPLE_FMT_S16P) fail("expected s16/s16p");
    char source_args[192], volume_args[96], name[64];
    av_channel_layout_default(&w->layout, w->channels);
    check(av_channel_layout_describe(&w->layout, name, sizeof name));
    snprintf(source_args, sizeof source_args, "sample_rate=48000:sample_fmt=%s:time_base=1/96000:channel_layout=%s", format, name);
    snprintf(volume_args, sizeof volume_args, "volume=%d/256:precision=fixed", gain);
    AVFilterContext *volume;
    check(avfilter_graph_create_filter(&w->source, avfilter_get_by_name("abuffer"), "in", source_args, NULL, w->graph));
    check(avfilter_graph_create_filter(&volume, avfilter_get_by_name("volume"), "volume", volume_args, NULL, w->graph));
    check(avfilter_graph_create_filter(&w->sink, avfilter_get_by_name("abuffersink"), "out", NULL, NULL, w->graph));
    check(avfilter_link(w->source, 0, volume, 0)); check(avfilter_link(volume, 0, w->sink, 0));
    check(avfilter_graph_config(w->graph, NULL));
    if (av_cmp_q(av_buffersink_get_time_base(w->sink), (AVRational){1, 96000}) ||
        av_buffersink_get_format(w->sink) != w->format || av_buffersink_get_sample_rate(w->sink) != 48000)
        fail("filter changed negotiated output properties");
}

static AVFrame *frame(struct workload *w, int64_t sequence, const uint8_t *pcm) {
    AVFrame *f = av_frame_alloc(); if (!f) fail("frame allocation");
    f->format = w->format; f->sample_rate = 48000; f->nb_samples = w->size;
    f->pts = sequence * 2 * w->size; f->duration = 2 * w->size;
    check(av_channel_layout_copy(&f->ch_layout, &w->layout));
    check(av_dict_set(&f->metadata, "volume-test", "frame-properties", 0));
    check(av_frame_get_buffer(f, 0));
    const int planar = av_sample_fmt_is_planar(w->format);
    for (int i = 0; i < w->size; ++i) for (int c = 0; c < w->channels; ++c) {
        int s = i * w->channels + c;
        AV_WN16(f->extended_data[planar ? c : 0] + 2 * (planar ? i : s), AV_RL16(pcm + 2*s));
    }
    return f;
}

static void pass(struct workload *w, AVFrame **frames, int64_t first, FILE *out) {
    for (int p = 0; p < w->packets; ++p) {
        AVFrame *f = w->output;
        uint8_t *original = frames[p]->data[0];
        check(av_buffersrc_add_frame_flags(w->source, frames[p], w->shared ? AV_BUFFERSRC_FLAG_KEEP_REF : 0));
        check(av_buffersink_get_frame(w->sink, f));
        if (f->format != w->format || av_channel_layout_compare(&f->ch_layout, &w->layout) ||
            f->sample_rate != 48000 || f->nb_samples != w->size ||
            f->pts != (first+p)*2*w->size || f->duration != 2*w->size)
            fail("output frame metadata mismatch");
        if (out) {
            const AVDictionaryEntry *tag = av_dict_get(f->metadata, "volume-test", NULL, 0);
            if (!tag || strcmp(tag->value, "frame-properties")) fail("frame dictionary lost");
            /* Non-unity positive gain must keep owned buffers and replace shared ones. */
            if ((original == f->data[0]) == w->shared) fail("unexpected frame ownership path");
            int planar = av_sample_fmt_is_planar(w->format);
            for (int i = 0; i < w->size; ++i) for (int c = 0; c < w->channels; ++c) {
                int s = i * w->channels + c; uint8_t b[2];
                AV_WL16(b, AV_RN16(f->extended_data[planar ? c : 0] + 2 * (planar ? i : s)));
                if (fwrite(b, 1, 2, out) != 2) fail("payload write");
            }
        }
        av_frame_unref(f);
    }
}

int main(int argc, char **argv) {
    if (argc != 8 && argc != 9) fail("format channels packet_samples gain_q8 shared cycles input [output]");
    struct workload w = {0}; w.channels=atoi(argv[2]); w.size=atoi(argv[3]); w.shared=atoi(argv[5]);
    const int cycles=atoi(argv[6]); if (w.channels<1 || w.size<1 || cycles<0) fail("invalid workload");
    configure(&w, argv[1], atoi(argv[4]));
    FILE *src=fopen(argv[7],"rb"); if (!src || fseek(src,0,SEEK_END)) fail("input open");
    long len=ftell(src); rewind(src); size_t packet=(size_t)w.size*w.channels*2;
    if (len<=0 || (size_t)len%packet) fail("incomplete corpus");
    w.packets=(int)((size_t)len/packet); uint8_t *data=malloc((size_t)len);
    if (!data || fread(data,1,(size_t)len,src)!=(size_t)len) fail("input read"); fclose(src);
    size_t count=(size_t)w.packets*(1+cycles); AVFrame **inputs=calloc(count,sizeof *inputs);
    if (!inputs) fail("input allocation");
    for (size_t n=0;n<count;++n) inputs[n]=frame(&w,(int64_t)n,data+(n%w.packets)*packet);
    free(data); FILE *dest=argc==9?fopen(argv[8],"wb"):NULL; if (argc==9&&!dest) fail("output open");
    pass(&w,inputs,0,dest); if (dest && fclose(dest)) fail("output close");
    uint64_t tick=now();
    for (int k=1;k<=cycles;++k) pass(&w,inputs+(size_t)k*w.packets,(int64_t)k*w.packets,NULL);
    uint64_t elapsed=now()-tick;
    check(av_buffersrc_add_frame_flags(w.source,NULL,0));
    if (av_buffersink_get_frame(w.sink,w.output)!=AVERROR_EOF) fail("unexpected buffered frame");
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n",elapsed,(uint64_t)w.packets*cycles,
           (uint64_t)w.packets*w.size*w.channels*cycles);
    for (size_t n=0;n<count;++n) av_frame_free(&inputs[n]);
    free(inputs); av_frame_free(&w.output); av_channel_layout_uninit(&w.layout); avfilter_graph_free(&w.graph);
    return 0;
}
