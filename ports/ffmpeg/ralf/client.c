/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdarg.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/samplefmt.h"

static void message(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        fprintf(stderr, "%d ", level);
        vfprintf(stderr, format, args);
    }
}

static int word(uint32_t *value)
{
    uint8_t encoded[4];
    size_t n = fread(encoded, 1, sizeof(encoded), stdin);
    if (!n && feof(stdin))
        return 0;
    if (n != sizeof(encoded))
        exit(2);
    *value = AV_RL32(encoded);
    return 1;
}

static void payload(uint8_t *dst, size_t size)
{
    if (fread(dst, 1, size, stdin) != size)
        exit(2);
}

static void pcm(FILE *out, const AVFrame *f)
{
    for (int ch = 0; ch < f->ch_layout.nb_channels; ++ch) {
        const int16_t *plane = (const int16_t *)f->extended_data[ch];
        for (int i = 0; i < f->nb_samples; ++i) {
            uint8_t pair[2];
            AV_WL16(pair, plane[i]);
            if (fwrite(pair, 1, sizeof(pair), out) != sizeof(pair))
                exit(2);
        }
    }
}

int main(int argc, char **argv)
{
    uint32_t size;
    if (argc != 2 || !word(&size))
        return 2;
    FILE *out = fopen(argv[1], "wb");
    if (!out)
        return 2;
    av_log_set_callback(message);
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_RALF);
    if (!codec)
        return 2;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *pkt = av_packet_alloc();
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    if (!ctx || !pkt || !frame)
        return 2;
    ctx->extradata_size = size;
    ctx->extradata = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!ctx->extradata)
        return 2;
    payload(ctx->extradata, size);
    ctx->pkt_timebase = (AVRational){ 1, 1000 };
    int rc = avcodec_open2(ctx, codec, NULL);
    printf("open %d %d %d %d\n", rc, ctx->sample_fmt, ctx->sample_rate,
           ctx->ch_layout.nb_channels);
    for (int step = 0; rc >= 0 && word(&size); ++step) {
        if (size == UINT32_MAX) {
            avcodec_flush_buffers(ctx);
            puts("flush");
            continue;
        }
        int sent;
        if (size == UINT32_MAX - 1) {
            sent = avcodec_send_packet(ctx, NULL);
        } else {
            if (av_new_packet(pkt, size) < 0)
                return 2;
            payload(pkt->data, size);
            pkt->pts = 3091 + 731 * step;
            pkt->dts = pkt->pts - 2;
            pkt->duration = 17;
            sent = avcodec_send_packet(ctx, pkt);
            av_packet_unref(pkt);
        }
        printf("send %d\n", sent);
        int got;
        while ((got = avcodec_receive_frame(ctx, frame)) >= 0) {
            printf("frame %d %d %d %d %" PRId64 " %" PRId64 " %" PRId64 "\n",
                   frame->nb_samples, frame->format, frame->sample_rate, frame->ch_layout.nb_channels,
                   frame->pts, frame->pkt_dts, frame->duration);
            pcm(out, frame);
            if (!held && !(held = av_frame_clone(frame)))
                return 2;
            av_frame_unref(frame);
        }
        printf("receive %d\n", got);
    }
    avcodec_free_context(&ctx);
    if (held) {
        puts("retained");
        pcm(out, held);
    }
    av_frame_free(&held);
    av_frame_free(&frame);
    av_packet_free(&pkt);
    return fclose(out) ? 2 : 0;
}
