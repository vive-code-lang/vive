/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/imgutils.h"

typedef struct Movie {
    AVFormatContext *format;
    AVPacket **packets;
    int stream, count;
} Movie;

static int load(Movie *m, const char *path)
{
    int ret = avformat_open_input(&m->format, path, NULL, NULL);
    if (ret < 0 || (ret = avformat_find_stream_info(m->format, NULL)) < 0)
        return ret;
    m->stream = av_find_best_stream(m->format, AVMEDIA_TYPE_VIDEO, -1, -1, NULL, 0);
    if (m->stream < 0)
        return m->stream;
    for (;;) {
        AVPacket *pkt = av_packet_alloc();
        if (!pkt)
            return AVERROR(ENOMEM);
        ret = av_read_frame(m->format, pkt);
        if (ret < 0) {
            av_packet_free(&pkt);
            return ret == AVERROR_EOF ? 0 : ret;
        }
        if (pkt->stream_index != m->stream) {
            av_packet_free(&pkt);
            continue;
        }
        if ((ret = av_dynarray_add_nofree(&m->packets, &m->count, pkt)) < 0) {
            av_packet_free(&pkt);
            return ret;
        }
    }
}

static uint64_t now(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

int main(int argc, char **argv)
{
    Movie m = {0};
    if (argc != 5 || load(&m, argv[1]) < 0)
        return 1;
    int repeats = atoi(argv[3]), timed = !strcmp(argv[4], "clock");
    if (repeats < 1 || (!timed && strcmp(argv[4], "proof")))
        return 1;
    FILE *gold = fopen(argv[2], "rb");
    if (!gold || fseek(gold, 0, SEEK_END))
        return 1;
    const long bytes = ftell(gold);
    rewind(gold);
    uint8_t *expected = av_malloc(bytes);
    if (!expected || fread(expected, 1, bytes, gold) != bytes || fclose(gold))
        return 1;
    const AVCodecParameters *par = m.format->streams[m.stream]->codecpar;
    if (par->codec_id != AV_CODEC_ID_LOCO || !m.count || bytes % m.count)
        return 2;
    const int frame_size = bytes / m.count;
    uint8_t *scratch = av_malloc(frame_size);
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_LOCO);
    AVFrame *frame = av_frame_alloc();
    if (!scratch || !codec || !frame)
        return 2;
    uint64_t elapsed = 0;
    for (int r = 0; r < repeats; r++) {
        AVCodecContext *ctx = avcodec_alloc_context3(codec);
        if (!ctx || avcodec_parameters_to_context(ctx, par) < 0)
            return 2;
        ctx->thread_count = 1;
        if (avcodec_open2(ctx, codec, NULL) < 0 ||
            av_image_get_buffer_size(ctx->pix_fmt, par->width, par->height, 1) != frame_size)
            return 2;
        for (int i = 0; i < m.count; i++) {
            const uint64_t begin = timed ? now() : 0;
            int ret = avcodec_send_packet(ctx, m.packets[i]);
            if (ret >= 0)
                ret = avcodec_receive_frame(ctx, frame);
            if (timed)
                elapsed += now() - begin;
            if (ret < 0 || frame->format != ctx->pix_fmt || frame->width != par->width ||
                frame->height != par->height || av_image_copy_to_buffer(scratch, frame_size,
                    (const uint8_t *const *)frame->data, frame->linesize, frame->format,
                    frame->width, frame->height, 1) != frame_size ||
                memcmp(scratch, expected + (size_t)i * frame_size, frame_size))
                return 3;
            av_frame_unref(frame);
        }
        avcodec_free_context(&ctx);
    }
    printf("{\"packets\":%d,\"frames\":%d,\"bytes\":%ld,\"repeat\":%d,\"elapsed_ns\":%"PRIu64"}\n",
           m.count, m.count, bytes, repeats, elapsed);
    for (int i = 0; i < m.count; i++)
        av_packet_free(&m.packets[i]);
    av_free(m.packets);
    avformat_close_input(&m.format);
    av_frame_free(&frame);
    av_free(scratch);
    av_free(expected);
    return 0;
}
