/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

static int refuse;

static int get_frame(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    if (refuse) {
        refuse = 0;
        return AVERROR(ENOMEM);
    }
    return avcodec_default_get_buffer2(ctx, frame, flags);
}

static uint32_t word(void)
{
    uint8_t buf[4];
    if (fread(buf, 1, sizeof(buf), stdin) != sizeof(buf)) exit(2);
    return AV_RL32(buf);
}

static void read_bytes(uint8_t *dst, size_t n)
{
    if (fread(dst, 1, n, stdin) != n) exit(2);
}

static void receive(AVCodecContext *ctx, AVFrame *frame)
{
    int status;
    while ((status = avcodec_receive_frame(ctx,frame)) == 0) {
        int channels = frame->ch_layout.nb_channels;
        int bytes = frame->nb_samples * channels * av_get_bytes_per_sample(frame->format);
        printf("frame %s %d %d %d %" PRId64 " ", av_get_sample_fmt_name(frame->format),
               frame->nb_samples, channels, frame->sample_rate, frame->pts);
        for (int i = 0; i < bytes; ++i) printf("%02x", frame->data[0][i]);
        putchar('\n');
        av_frame_unref(frame);
    }
    printf("receive %d\n", status);
}

int main(void)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_MP4ALS);
    AVCodecContext *ctx = NULL;
    AVFrame *frame = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    int op;
    if (!codec || !frame || !pkt) return 2;
    while ((op = getchar()) != EOF) {
        if (op == 'C') {
            avcodec_free_context(&ctx);
            ctx = avcodec_alloc_context3(codec);
            if (!ctx) return 2;
            refuse = 0;
            ctx->get_buffer2 = get_frame;
            ctx->thread_count = 1;
            ctx->err_recognition = word();
            ctx->pkt_timebase = (AVRational){1, 48000};
            unsigned size = word();
            if (size) {
                ctx->extradata = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
                if (!ctx->extradata) return 2;
                ctx->extradata_size = size;
                read_bytes(ctx->extradata,size);
            }
            int status = avcodec_open2(ctx,codec,NULL);
            printf("open %d", status);
            if (status >= 0)
                printf(" %s %d %d %d", av_get_sample_fmt_name(ctx->sample_fmt), ctx->sample_rate,
                       ctx->bits_per_raw_sample, ctx->ch_layout.nb_channels);
            putchar('\n');
        } else if (op == 'P') {
            unsigned pts = word(), size = word();
            if (av_new_packet(pkt,size) < 0) return 2;
            read_bytes(pkt->data,size);
            pkt->pts = pts;
            printf("send %d\n", avcodec_send_packet(ctx,pkt));
            av_packet_unref(pkt);
            receive(ctx,frame);
        } else if (op == 'F') {
            avcodec_flush_buffers(ctx);
            puts("flush");
        } else if (op == 'R') {
            refuse = 1;
        } else if (op == 'D') {
            printf("drain %d\n", avcodec_send_packet(ctx,NULL));
            receive(ctx,frame);
        } else {
            return 2;
        }
    }
    av_packet_free(&pkt);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    return 0;
}
