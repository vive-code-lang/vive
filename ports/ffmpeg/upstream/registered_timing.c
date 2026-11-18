/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Run one in-process batch. Inputs are resident before either clock starts. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/cpu.h"
#include "libavutil/file.h"
#include "libavutil/frame.h"
#include "libavutil/mem.h"
#include "libavutil/sha.h"
#include "libavutil/sha512.h"
#include "libavutil/time.h"

static void ok(int rc)
{
    if (rc < 0) {
        fprintf(stderr, "%s\n", av_err2str(rc));
        exit(1);
    }
}

typedef struct Clip {
    AVFrame *frames[6];
    int w, h;
} Clip;

static Clip load_clip(int width, int height, const char *path)
{
    FILE *in = fopen(path, "rb");
    if (!in) {
        perror(path);
        exit(1);
    }
    Clip clip = { .w = width, .h = height };
    for (int i = 0; i < 6; i++) {
        AVFrame *f = av_frame_alloc();
        f->format = AV_PIX_FMT_YUV420P;
        f->width = width;
        f->height = height;
        ok(av_frame_get_buffer(f, 0));
        for (int k = 0; k < 3; k++) {
            size_t w = width >> !!k;
            for (int y = 0; y < (height >> !!k); y++)
                if (fread(f->data[k] + y * f->linesize[k], 1, w, in) != w)
                    ok(AVERROR_EOF);
        }
        clip.frames[i] = f;
    }
    fclose(in);
    return clip;
}

typedef struct Batch {
    int64_t setup_us, work_us, observation;
} Batch;

static int sample(AVFrame *f, int i)
{
    return f->data[0][(i * 31) % f->width + f->linesize[0] * ((i * 7) % f->height)];
}

static Batch filter_clip(Clip clip, const char *name, const char *options, int count)
{
    Batch r = {0};
    char spec[96];
    snprintf(spec, sizeof(spec), "video_size=%dx%d:pix_fmt=yuv420p:time_base=1/25:pixel_aspect=1/1", clip.w, clip.h);
    AVFrame *output = av_frame_alloc();
    AVFilterContext *src, *filter, *sink;
    int64_t start = av_gettime_relative();
    AVFilterGraph *g = avfilter_graph_alloc();
    g->nb_threads = 1;
    ok(avfilter_graph_create_filter(&src, avfilter_get_by_name("buffer"), "src", spec, NULL, g));
    ok(avfilter_graph_create_filter(&filter, avfilter_get_by_name(name), "op", options, NULL, g));
    ok(avfilter_graph_create_filter(&sink, avfilter_get_by_name("buffersink"), "sink", NULL, NULL, g));
    ok(avfilter_link(src, 0, filter, 0));
    ok(avfilter_link(filter, 0, sink, 0));
    ok(avfilter_graph_config(g, NULL));
    r.setup_us = av_gettime_relative() - start;
    for (int i = 0; i < count + 6; i++) {
        if (i == 6)
            start = av_gettime_relative();
        AVFrame *frame = clip.frames[i % 6];
        frame->pts = i;
        ok(av_buffersrc_add_frame_flags(src, frame, AV_BUFFERSRC_FLAG_KEEP_REF));
        ok(av_buffersink_get_frame(sink, output));
        r.observation += sample(output, i);
        av_frame_unref(output);
    }
    r.work_us = av_gettime_relative() - start;
    avfilter_graph_free(&g);
    av_frame_free(&output);
    return r;
}

static Batch encode_clip(Clip clip, const char *name, int count)
{
    Batch r = {0};
    const AVCodec *codec = avcodec_find_encoder_by_name(name);
    AVPacket *pkt = av_packet_alloc();
    int64_t start = av_gettime_relative();
    AVCodecContext *c = avcodec_alloc_context3(codec);
    c->thread_count = 1;
    c->width = clip.w;
    c->height = clip.h;
    c->time_base = (AVRational){1,25};
    c->pix_fmt = AV_PIX_FMT_YUV420P;
    c->max_b_frames = 2;
    c->gop_size = 12;
    c->bit_rate = 550000;
    c->flags |= AV_CODEC_FLAG_BITEXACT;
    ok(avcodec_open2(c, codec, NULL));
    r.setup_us = av_gettime_relative() - start;
    start = av_gettime_relative();
    for (int i = 0; i <= count; i++) {
        AVFrame *frame = clip.frames[i % 6];
        frame->pts = i;
        ok(avcodec_send_frame(c, i == count ? NULL : frame));
        int rc;
        while ((rc = avcodec_receive_packet(c,pkt)) >= 0) {
            r.observation += pkt->size;
            av_packet_unref(pkt);
        }
        if (rc != AVERROR_EOF && rc != AVERROR(EAGAIN))
            ok(rc);
    }
    r.work_us = av_gettime_relative() - start;
    av_packet_free(&pkt);
    avcodec_free_context(&c);
    return r;
}

static Batch decode_image(const char *name, const char *path, int count)
{
    Batch r = {0};
    uint8_t *src;
    size_t n;
    ok(av_file_map(path, &src, &n, 0, NULL));
    AVPacket *pkt = av_packet_alloc();
    ok(av_new_packet(pkt, n));
    memcpy(pkt->data, src, n);
    av_file_unmap(src, n);
    AVFrame *f = av_frame_alloc();
    const AVCodec *codec = avcodec_find_decoder_by_name(name);
    int64_t start = av_gettime_relative();
    AVCodecContext *c = avcodec_alloc_context3(codec);
    c->thread_count = 1;
    ok(avcodec_open2(c, codec, NULL));
    r.setup_us = av_gettime_relative() - start;
    for (int i = 0; i <= count; i++) {
        if (i == 1)
            start = av_gettime_relative();
        ok(avcodec_send_packet(c, pkt));
        ok(avcodec_receive_frame(c, f));
        r.observation += sample(f, i);
        av_frame_unref(f);
    }
    r.work_us = av_gettime_relative() - start;
    av_frame_free(&f);
    av_packet_free(&pkt);
    avcodec_free_context(&c);
    return r;
}

static Batch digest(int bits, int n, int count)
{
    Batch r = {0};
    uint8_t *data = av_malloc(n), out[64];
    for (int i = 0; i < n; i++)
        data[i] = i * 31 + 3;
    struct AVSHA *ctx = av_sha_alloc();
    struct AVSHA512 *wide = av_sha512_alloc();
    int64_t start = av_gettime_relative();
    for (int i = 0; i < count; i++) {
        if (bits == 512) {
            ok(av_sha512_init(wide, bits));
            av_sha512_update(wide, data, n);
            av_sha512_final(wide, out);
        } else {
            ok(av_sha_init(ctx, bits));
            av_sha_update(ctx, data, n);
            av_sha_final(ctx, out);
        }
        r.observation += out[0];
    }
    r.work_us = av_gettime_relative() - start;
    av_free(ctx);
    av_free(wide);
    av_free(data);
    return r;
}

int main(int argc, char **argv)
{
    if (argc < 5)
        return 2;
    int count = atoi(argv[2]);
    Batch r;
    av_log_set_level(AV_LOG_ERROR);
    if (getenv("VIVE_BENCH_PORTABLE"))
        av_force_cpu_flags(0);
    if (!strcmp(argv[1], "digest")) {
        r = digest(atoi(argv[3]), atoi(argv[4]), count);
    } else if (!strcmp(argv[1], "decode")) {
        r = decode_image(argv[3], argv[4], count);
    } else {
        if (argc < 7)
            return 2;
        Clip clip = load_clip(atoi(argv[4]), atoi(argv[5]), argv[6]);
        if (!strcmp(argv[1], "encode"))
            r = encode_clip(clip, argv[3], count);
        else
            r = filter_clip(clip, argv[3], argv[7], count);
        for (int i = 0; i < 6; i++)
            av_frame_free(&clip.frames[i]);
    }
    printf("%lld %lld %lld\n", (long long)r.setup_us, (long long)r.work_us, (long long)r.observation);
}
