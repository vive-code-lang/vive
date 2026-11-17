/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Borrow padded frames with either stride; retain all packets until after drain. */
#include <stdio.h>
#include <stdlib.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/opt.h"
#include "libavutil/pixdesc.h"

static void check(int status)
{
    if (status < 0) {
        fprintf(stderr, "%s\n", av_err2str(status));
        exit(1);
    }
}

typedef struct { int calls, reject; } Allocator;

static int packet_buffer(AVCodecContext *ctx, AVPacket *packet, int flags)
{
    Allocator *a = ctx->opaque;
    if (a->calls++ == a->reject)
        return AVERROR(ENOSPC);
    return avcodec_default_get_encode_buffer(ctx, packet, flags);
}

int main(int argc, char **argv)
{
    if (argc != 7)
        return 1;
    const AVCodec *codec = avcodec_find_encoder(AV_CODEC_ID_JPEGLS);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    ctx->pix_fmt = av_get_pix_fmt(argv[1]);
    ctx->width = atoi(argv[2]);
    ctx->height = atoi(argv[3]);
    ctx->time_base = (AVRational){ 1, 25 };
    ctx->thread_count = 1;
    Allocator allocator = { 0, atoi(argv[6]) };
    ctx->get_encode_buffer = packet_buffer;
    ctx->opaque = &allocator;
    av_log_set_level(AV_LOG_QUIET);
    check(av_opt_set_int(ctx->priv_data, "pred", atoi(argv[4]), 0));
    check(avcodec_open2(ctx, codec, NULL));
    const size_t bytes = ctx->width * av_pix_fmt_desc_get(ctx->pix_fmt)->comp[0].step;
    AVPacket *packets[3] = { 0 };
    for (int n = 0; n < 3; n++) {
        AVFrame *frame = av_frame_alloc();
        frame->format = ctx->pix_fmt;
        frame->width = ctx->width;
        frame->height = ctx->height;
        frame->pts = n;
        check(av_frame_get_buffer(frame, 64));
        if (atoi(argv[5])) {
            frame->data[0] += (ptrdiff_t)(frame->height - 1) * frame->linesize[0];
            frame->linesize[0] = -frame->linesize[0];
        }
        for (int y = 0; y < frame->height; y++) {
            uint8_t *row = frame->data[0] + (ptrdiff_t)y * frame->linesize[0];
            if (fread(row, 1, bytes, stdin) != bytes)
                return 2;
        }
        int status = avcodec_send_frame(ctx, frame);
        av_frame_free(&frame);
        if (status == AVERROR(ENOSPC) && n == allocator.reject)
            continue;
        check(status);
        packets[n] = av_packet_alloc();
        status = avcodec_receive_packet(ctx, packets[n]);
        if (status == AVERROR(ENOSPC) && n == allocator.reject) {
            av_packet_free(&packets[n]);
            continue;
        }
        check(status);
    }
    if (allocator.calls != 3 || (allocator.reject >= 0 && packets[allocator.reject]))
        return 3;
    check(avcodec_send_frame(ctx, NULL));
    AVPacket *drained = av_packet_alloc();
    if (avcodec_receive_packet(ctx, drained) != AVERROR_EOF)
        return 3;
    av_packet_free(&drained);
    avcodec_free_context(&ctx);
    for (int n = 0; n < 3; n++) {
        AVPacket *packet = packets[n];
        if (!packet)
            continue;
        uint8_t header[16];
        AV_WL64(header, packet->pts);
        AV_WL32(header + 8, packet->flags);
        AV_WL32(header + 12, packet->size);
        fwrite(header, 1, sizeof(header), stdout);
        fwrite(packet->data, 1, packet->size, stdout);
        av_packet_free(&packets[n]);
    }
    return ferror(stdout);
}
