/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/buffersink.h"
#include "libavutil/buffer.h"
#include "libavutil/channel_layout.h"
#include "libavutil/dict.h"
#include "libavutil/frame.h"
#include "libavutil/mem.h"

#define CHECK(expr) do { if (!(expr)) { fprintf(stderr, "line %d failed: %s\n", __LINE__, #expr); exit(1); } } while (0)

typedef struct Graph {
    AVFilterGraph *graph;
    AVFilterContext *src, *sink;
} Graph;

static Graph graph(int audio, int chain)
{
    Graph g = { .graph = avfilter_graph_alloc() };
    AVFilterContext *last;
    const char *args = audio ? "time_base=1/48000:sample_rate=48000:sample_fmt=s16p:channel_layout=stereo"
                             : "video_size=3x2:pix_fmt=gray:time_base=1/25:sar=1/1:colorspace=bt709";
    CHECK(g.graph);
    g.graph->nb_threads = 1;
    CHECK(avfilter_graph_create_filter(&g.src, avfilter_get_by_name(audio ? "abuffer" : "buffer"),
                                       "source", args, NULL, g.graph) == 0);
    CHECK(avfilter_graph_create_filter(&g.sink, avfilter_get_by_name(audio ? "abuffersink" : "buffersink"),
                                       "sink", NULL, NULL, g.graph) == 0);
    last = g.src;
    if (chain) {
        AVFilterContext *pass;
        CHECK(avfilter_graph_create_filter(&pass, avfilter_get_by_name(audio ? "anull" : "null"),
                                           "pass", NULL, NULL, g.graph) == 0);
        CHECK(avfilter_link(last, 0, pass, 0) == 0);
        last = pass;
    }
    CHECK(avfilter_link(last, 0, g.sink, 0) == 0);
    CHECK(avfilter_graph_config(g.graph, NULL) == 0);
    return g;
}

static void count_free(void *p, uint8_t *data)
{
    ++*(int *)p;
    av_free(data);
}

/* AVFrame.data points into its own refcounted allocation, using a negative stride. */
static AVFrame *video(int id, int *released)
{
    AVFrame *f = av_frame_alloc();
    uint8_t *data = av_mallocz(96);
    AVFrameSideData *side;
    CHECK(f && data);
    f->buf[0] = av_buffer_create(data, 96, count_free, released, 0);
    CHECK(f->buf[0]);
    f->data[0] = data + 32;
    f->linesize[0] = -16;
    f->format = AV_PIX_FMT_GRAY8;
    f->width = 3;
    f->height = 2;
    f->pts = id * 3 - 5;
    f->duration = 3;
    for (int y = 0; y < 2; ++y)
        for (int x = 0; x < 3; ++x)
            f->data[0][y * f->linesize[0] + x] = 30 * id + 3 * y + x;
    CHECK(av_dict_set(&f->metadata, "origin", "public-buffer", 0) == 0);
    side = av_frame_new_side_data(f, AV_FRAME_DATA_SEI_UNREGISTERED, 17);
    CHECK(side);
    memset(side->data, id + 1, side->size);
    return f;
}

static void check_video(const AVFrame *f, int id)
{
    const AVDictionaryEntry *tag = av_dict_get(f->metadata, "origin", NULL, 0);
    AVFrameSideData *side = av_frame_get_side_data(f, AV_FRAME_DATA_SEI_UNREGISTERED);
    CHECK(f->pts == id * 3 - 5 && f->duration == 3 && f->width == 3 && f->height == 2);
    CHECK(tag && !strcmp(tag->value, "public-buffer") && side && side->data[16] == id + 1);
    for (int y = 0; y < 2; ++y)
        for (int x = 0; x < 3; ++x)
            CHECK(f->data[0][y * f->linesize[0] + x] == 30 * id + 3 * y + x);
}

static void video_queue(void)
{
    Graph g = graph(0, 1);
    int released[3] = { 0 };
    AVFrame *in[3], *out = av_frame_alloc();
    uint8_t *address[3];
    CHECK(av_buffersink_get_frame_flags(g.sink, out, AV_BUFFERSINK_FLAG_NO_REQUEST) == AVERROR(EAGAIN));
    CHECK(av_buffersrc_get_nb_failed_requests(g.src) == 0);
    CHECK(av_buffersink_get_frame(g.sink, out) == AVERROR(EAGAIN));
    CHECK(av_buffersrc_get_nb_failed_requests(g.src) > 0);
    for (int i = 0; i < 3; ++i) {
        in[i] = video(i, &released[i]);
        address[i] = in[i]->data[0];
        if (i == 1) {
            CHECK(av_buffersrc_write_frame(g.src, in[i]) == 0);
            CHECK(in[i]->data[0] == address[i] && av_buffer_get_ref_count(in[i]->buf[0]) == 2);
        } else {
            CHECK(av_buffersrc_add_frame_flags(g.src, in[i], i == 2 ? AV_BUFFERSRC_FLAG_PUSH : 0) == 0);
            CHECK(!in[i]->buf[0] && !in[i]->data[0]);
        }
    }
    CHECK(av_buffersrc_get_nb_failed_requests(g.src) == 0);
    CHECK(av_buffersrc_close(g.src, 9, AV_BUFFERSRC_FLAG_PUSH) == 0);
    CHECK(av_buffersrc_get_status(g.src) != 0);
    for (int i = 0; i < 3; ++i) {
        CHECK(av_buffersink_get_frame_flags(g.sink, NULL, AV_BUFFERSINK_FLAG_PEEK) == 0);
        CHECK(av_buffersink_get_frame_flags(g.sink, out, AV_BUFFERSINK_FLAG_PEEK | AV_BUFFERSINK_FLAG_NO_REQUEST) == 0);
        CHECK(out->data[0] == address[i] && out->linesize[0] == -16);
        check_video(out, i);
        av_frame_unref(out);
        CHECK(av_buffersink_get_frame(g.sink, out) == 0);
        CHECK(out->data[0] == address[i] && out->colorspace == av_buffersink_get_colorspace(g.sink));
        check_video(out, i);
        av_frame_unref(out);
        CHECK(released[i] == (i == 1 ? 0 : 1));
        av_frame_free(&in[i]);
        CHECK(released[i] == 1);
    }
    CHECK(av_buffersink_get_frame(g.sink, out) == AVERROR_EOF);
    CHECK(av_buffersink_get_frame_flags(g.sink, out, AV_BUFFERSINK_FLAG_NO_REQUEST) == AVERROR_EOF);
    av_frame_free(&out);
    avfilter_graph_free(&g.graph);
    puts("video queue: move/keep/push/peek, 3 ordered frames, 3 physical releases, repeated EOF");
}

static void video_refusal(void)
{
    Graph g = graph(0, 0);
    int released[3] = { 0 };
    AVFrame *a = video(0, &released[0]), *b = video(1, &released[1]);
    AVFrame *c = video(2, &released[2]), *out = av_frame_alloc();
    uint8_t *original = a->data[0];
    for (int keep = 0; keep < 2; ++keep) {
        av_max_alloc(1);
        int ret = av_buffersrc_add_frame_flags(g.src, a, keep ? AV_BUFFERSRC_FLAG_KEEP_REF : 0);
        av_max_alloc(INT_MAX);
        CHECK(ret == AVERROR(ENOMEM) && a->data[0] == original && av_buffer_get_ref_count(a->buf[0]) == 1);
    }
    CHECK(av_buffersrc_add_frame(g.src, a) == 0 && !a->buf[0]);
    av_max_alloc(1);
    int ret = av_buffersink_get_frame_flags(g.sink, out, AV_BUFFERSINK_FLAG_PEEK);
    av_max_alloc(INT_MAX);
    CHECK(ret == AVERROR(ENOMEM) && !out->buf[0] && !released[0]);
    CHECK(av_buffersink_get_frame(g.sink, out) == 0 && out->data[0] == original);
    av_frame_unref(out);
    CHECK(released[0] == 1);
    CHECK(av_buffersrc_add_frame(g.src, b) == 0);
    CHECK(av_buffersink_get_frame_flags(g.sink, NULL, AV_BUFFERSINK_FLAG_PEEK) == 0);
    CHECK(av_buffersrc_add_frame(g.src, c) == 0);
    CHECK(av_buffersrc_add_frame(g.src, NULL) == 0);
    avfilter_graph_free(&g.graph);
    CHECK(released[1] == 1 && released[2] == 1);
    av_frame_free(&a);
    av_frame_free(&b);
    av_frame_free(&c);
    av_frame_free(&out);
    puts("video refusal: move/clone ENOMEM preserve input, peek ENOMEM preserves cached owner, cached and queued owners drop");
}

static void video_borrowed(void)
{
    Graph g = graph(0, 0);
    AVFrame *f = av_frame_alloc(), *out = av_frame_alloc();
    uint8_t pixels[6] = { 3, 9, 2, 8, 1, 7 };
    CHECK(f && out);
    f->data[0] = pixels;
    f->linesize[0] = 3;
    f->format = AV_PIX_FMT_GRAY8;
    f->width = 3;
    f->height = 2;
    f->pts = 17;
    CHECK(av_buffersrc_add_frame(g.src, f) == 0 && f->data[0] == pixels && !f->buf[0]);
    pixels[0] = 99;
    CHECK(av_buffersink_get_frame(g.sink, out) == 0 && out->buf[0] && out->data[0][0] == 3);
    CHECK(out->data[0][out->linesize[0] + 2] == 7);
    CHECK(av_buffersrc_add_frame_flags(g.src, NULL, AV_BUFFERSRC_FLAG_PUSH) == 0);
    CHECK(av_buffersrc_add_frame_flags(g.src, f, AV_BUFFERSRC_FLAG_KEEP_REF) == AVERROR_EOF);
    CHECK(f->data[0] == pixels);
    av_frame_free(&out);
    av_frame_free(&f);
    avfilter_graph_free(&g.graph);
    puts("video borrowed: nonrefcounted pixels copied, caller stays live after EOF");
}

static AVFrame *audio(int pts, int samples)
{
    AVFrame *f = av_frame_alloc();
    CHECK(f);
    f->pts = pts;
    f->sample_rate = 48000;
    f->format = AV_SAMPLE_FMT_S16P;
    f->nb_samples = samples;
    av_channel_layout_default(&f->ch_layout, 2);
    CHECK(av_frame_get_buffer(f, 0) == 0);
    for (int ch = 0; ch < 2; ++ch)
        for (int i = 0; i < samples; ++i)
            ((int16_t *)f->extended_data[ch])[i] = 1000 * (ch + 1) + pts + i;
    return f;
}

static void audio_samples(int fixed)
{
    Graph g = graph(1, 1);
    AVFrame *out = av_frame_alloc();
    int pts = 0;
    const int input_sizes[] = { 3, 5, 2 };
    if (fixed)
        av_buffersink_set_frame_size(g.sink, 4);
    for (int i = 0; i < 3; ++i) {
        AVFrame *f = audio(pts, input_sizes[i]);
        CHECK(av_buffersrc_add_frame(g.src, f) == 0 && !f->buf[0]);
        pts += input_sizes[i];
        av_frame_free(&f);
    }
    CHECK(av_buffersrc_add_frame_flags(g.src, NULL, AV_BUFFERSRC_FLAG_PUSH) == 0);
    pts = 0;
    for (int i = 0; i < 3; ++i) {
        CHECK((fixed ? av_buffersink_get_frame(g.sink, out) : av_buffersink_get_samples(g.sink, out, 4)) == 0);
        CHECK(out->pts == pts && out->nb_samples == (i == 2 ? 2 : 4));
        CHECK(out->ch_layout.nb_channels == 2 && out->sample_rate == 48000);
        for (int ch = 0; ch < 2; ++ch)
            for (int j = 0; j < out->nb_samples; ++j)
                CHECK(((int16_t *)out->extended_data[ch])[j] == 1000 * (ch + 1) + pts + j);
        pts += out->nb_samples;
        av_frame_unref(out);
    }
    CHECK((fixed ? av_buffersink_get_frame(g.sink, out) : av_buffersink_get_samples(g.sink, out, 4)) == AVERROR_EOF);
    av_frame_free(&out);
    avfilter_graph_free(&g.graph);
    puts(fixed ? "audio frame_size: 4+4+2 ordered stereo samples" :
                 "audio get_samples: 4+4+2 ordered stereo samples");
}

static void audio_refusal(void)
{
    Graph g = graph(1, 0);
    AVFrame *f = audio(4, 3), *out = av_frame_alloc();
    AVBufferRef *hold = av_buffer_ref(f->buf[0]);
    CHECK(hold);
    f->sample_rate = 44100;
    CHECK(av_buffersrc_add_frame(g.src, f) == AVERROR(EINVAL) && f->buf[0]);
    CHECK(av_buffersrc_add_frame_flags(g.src, f, AV_BUFFERSRC_FLAG_KEEP_REF |
                                      AV_BUFFERSRC_FLAG_NO_CHECK_FORMAT) == AVERROR_PATCHWELCOME);
    CHECK(f->buf[0] && av_buffer_get_ref_count(hold) == 2);
    CHECK(av_buffersrc_add_frame_flags(g.src, f, AV_BUFFERSRC_FLAG_NO_CHECK_FORMAT) == AVERROR_PATCHWELCOME);
    CHECK(!f->buf[0] && av_buffer_get_ref_count(hold) == 1);
    av_buffer_unref(&hold);
    av_frame_free(&f);
    f = audio(4, 3);
    av_channel_layout_uninit(&f->ch_layout);
    f->ch_layout.order = AV_CHANNEL_ORDER_UNSPEC;
    f->ch_layout.nb_channels = 2;
    CHECK(av_buffersrc_write_frame(g.src, f) == 0 && f->ch_layout.order == AV_CHANNEL_ORDER_NATIVE);
    CHECK(av_buffersink_get_frame(g.sink, out) == 0 && out->pts == 4);
    av_frame_free(&out);
    av_frame_free(&f);
    avfilter_graph_free(&g.graph);
    puts("audio refusal: validation EINVAL retains owner, post-submit refusal consumes move or clone, unspecified layout resolves");
}

#include "parameter_probe.h"

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc != 2) return 2;
    if (!strcmp(argv[1], "queue")) video_queue();
    else if (!strcmp(argv[1], "refusal")) video_refusal();
    else if (!strcmp(argv[1], "borrowed")) video_borrowed();
    else if (!strcmp(argv[1], "samples")) audio_samples(0);
    else if (!strcmp(argv[1], "fixed")) audio_samples(1);
    else if (!strcmp(argv[1], "audio-refusal")) audio_refusal();
    else if (!strcmp(argv[1], "params-video")) params_side(0);
    else if (!strcmp(argv[1], "params-audio")) params_side(1);
    else if (!strcmp(argv[1], "params-refusal")) params_refusal();
    else if (!strcmp(argv[1], "params-hw")) params_hw();
    else return 2;
    return 0;
}
