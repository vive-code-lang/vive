/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/mem.h"

static AVFrame *picture(uint8_t color, int64_t pts)
{
    AVFrame *frame = av_frame_alloc();
    assert(frame);
    frame->format = AV_PIX_FMT_RGB24;
    frame->width = 11;
    frame->height = 5;
    frame->pts = pts;
    assert(av_frame_get_buffer(frame, 32) == 0);
    for (int y = 0; y < frame->height; ++y)
        memset(frame->data[0] + y * frame->linesize[0], color, 33);
    return frame;
}

int main(int argc, char **argv)
{
    if (argc != 2)
        return 2;
    int preserve = atoi(argv[1]);
    const AVCodec *codec = avcodec_find_encoder(AV_CODEC_ID_QTRLE);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVPacket *pkt = av_packet_alloc();
    assert(ctx && pkt);
    ctx->pix_fmt = AV_PIX_FMT_RGB24;
    ctx->width = 11;
    ctx->height = 5;
    ctx->gop_size = 100;
    ctx->thread_count = 1;
    ctx->time_base = (AVRational){1, 25};
    assert(avcodec_open2(ctx, codec, NULL) == 0);
    AVFrame *first = picture(0x19, 0), *second = picture(0xd3, 1), *retry = picture(0x19, 2);

    /* A pending first packet lets FFmpeg accept the second input. Receiving
     * the first packet leaves the second frame queued before we impose the cap. */
    assert(avcodec_send_frame(ctx, first) == 0 && avcodec_send_frame(ctx, second) == 0);
    assert(avcodec_receive_packet(ctx, pkt) == 0 && (pkt->flags & AV_PKT_FLAG_KEY) && pkt->pts == 0);
    int first_size = pkt->size;
    av_packet_unref(pkt);
    int before = av_buffer_get_ref_count(first->buf[0]);
    av_max_alloc(1);
    int middle = avcodec_receive_packet(ctx, pkt);
    av_max_alloc(INT_MAX);
    int after = av_buffer_get_ref_count(first->buf[0]), refused_size = pkt->size;
    assert(middle == AVERROR(ENOMEM) && !refused_size && before == 2 && after == (preserve ? 2 : 1));

    assert(avcodec_send_frame(ctx, retry) == 0 && avcodec_receive_packet(ctx, pkt) == 0);
    int retry_size = pkt->size, retry_key = !!(pkt->flags & AV_PKT_FLAG_KEY);
    assert(pkt->pts == 2 && retry_key == !preserve && retry_size == (preserve ? 7 : first_size));
    av_packet_unref(pkt);
    assert(avcodec_send_frame(ctx, NULL) == 0 && avcodec_receive_packet(ctx, pkt) == AVERROR_EOF);
    avcodec_free_context(&ctx);
    av_packet_free(&pkt);
    assert(av_buffer_get_ref_count(retry->buf[0]) == 1);
    av_frame_free(&first);
    av_frame_free(&second);
    av_frame_free(&retry);
    printf("{\"ref_status\":%d,\"refused_packet_size\":%d,\"previous_buffer_refs_before\":%d,"
           "\"previous_buffer_refs_after\":%d,\"first_packet_size\":%d,\"retry_key\":%d,\"retry_size\":%d}\n",
           middle, refused_size, before, after, first_size, retry_key, retry_size);
    return 0;
}
