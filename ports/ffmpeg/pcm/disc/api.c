/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/channel_layout.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/samplefmt.h"

static const AVChannelLayout layouts[] = {
    [1] = AV_CHANNEL_LAYOUT_MONO, [3] = AV_CHANNEL_LAYOUT_STEREO,
    [4] = AV_CHANNEL_LAYOUT_SURROUND, [5] = AV_CHANNEL_LAYOUT_2_1,
    [6] = AV_CHANNEL_LAYOUT_4POINT0, [7] = AV_CHANNEL_LAYOUT_2_2,
    [8] = AV_CHANNEL_LAYOUT_5POINT0, [9] = AV_CHANNEL_LAYOUT_5POINT1,
    [10] = AV_CHANNEL_LAYOUT_7POINT0, [11] = AV_CHANNEL_LAYOUT_7POINT1,
};

static int short_decode_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret >= 0 && frame->nb_samples > 0) {
        AVBufferRef *buf = av_frame_get_plane_buffer(frame, 0);
        size_t n = (size_t)frame->nb_samples * frame->ch_layout.nb_channels * av_get_bytes_per_sample(frame->format);
        buf->size = frame->data[0] - buf->data + n - 1;
    }
    return ret;
}

int main(int argc, char **argv)
{
    if (argc != 6)
        return 2;
    int encode = !strcmp(argv[1], "encode");
    const AVCodec *codec = encode ? avcodec_find_encoder_by_name(argv[2]) : avcodec_find_decoder_by_name(argv[2]);
    if (!codec)
        return 2;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    if (!ctx || !frame || !pkt)
        return 2;
    av_log_set_level(AV_LOG_QUIET);
    if (encode) {
        ctx->ch_layout = layouts[atoi(argv[3])];
        ctx->sample_rate = atoi(argv[4]);
        ctx->sample_fmt = atoi(argv[5]) == 16 ? AV_SAMPLE_FMT_S16 : AV_SAMPLE_FMT_S32;
        ctx->time_base = (AVRational){1, ctx->sample_rate};
    }
    if (!encode && getenv("DISC_SHORT_FRAME"))
        ctx->get_buffer2 = short_decode_buffer;
    int ret = avcodec_open2(ctx, codec, NULL);
    fprintf(stderr, "OPEN %d %d %d %d %" PRId64 "\n", ret, ctx->bits_per_coded_sample,
            ctx->frame_size, ctx->block_align, ctx->bit_rate);
    if (ret >= 0) {
        uint8_t head[4];
        for (int i = 0; fread(head, 1, 4, stdin) == 4; i++) {
            int n = AV_RB32(head);
            if (encode) {
                frame->format = ctx->sample_fmt;
                frame->sample_rate = ctx->sample_rate;
                frame->nb_samples = n / (ctx->ch_layout.nb_channels * av_get_bytes_per_sample(frame->format));
                frame->pts = 17 + i;
                if (av_channel_layout_copy(&frame->ch_layout, &ctx->ch_layout) < 0 ||
                    av_frame_get_buffer(frame, 0) < 0 || fread(frame->data[0], 1, n, stdin) != (size_t)n)
                    return 2;
                if (getenv("DISC_SHORT_FRAME")) {
                    AVBufferRef *buf = av_frame_get_plane_buffer(frame, 0);
                    buf->size = frame->data[0] - buf->data + n - 1;
                }
                ret = avcodec_send_frame(ctx, frame);
                av_frame_unref(frame);
                fprintf(stderr, "SEND %d %d\n", i, ret);
                while ((ret = avcodec_receive_packet(ctx, pkt)) >= 0) {
                    fprintf(stderr, "PACKET %d %d %" PRId64 " %" PRId64 " %d\n",
                            i, pkt->size, pkt->pts, pkt->duration, pkt->flags);
                    fwrite(pkt->data, 1, pkt->size, stdout);
                    av_packet_unref(pkt);
                }
            } else {
                if (av_new_packet(pkt, n + 1) < 0)
                    return 2;
                /* Exercise packet payloads that are not naturally aligned. */
                pkt->data++;
                pkt->size--;
                pkt->pts = 17 + i;
                if (fread(pkt->data, 1, n, stdin) != (size_t)n)
                    return 2;
                ret = avcodec_send_packet(ctx, pkt);
                av_packet_unref(pkt);
                fprintf(stderr, "SEND %d %d\n", i, ret);
                while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
                    size_t size = (size_t)frame->nb_samples * frame->ch_layout.nb_channels *
                                  av_get_bytes_per_sample(frame->format);
                    fprintf(stderr, "FRAME %d %zu %d %" PRId64 " %d %d %d %" PRIx64 " %d %d %" PRId64 "\n",
                            i, size, frame->nb_samples, frame->pts, frame->format, frame->sample_rate,
                            frame->ch_layout.nb_channels, frame->ch_layout.u.mask, ctx->bits_per_coded_sample,
                            ctx->bits_per_raw_sample, ctx->bit_rate);
                    fwrite(frame->data[0], 1, size, stdout);
                    av_frame_unref(frame);
                }
            }
            fprintf(stderr, "NEXT %d %d\n", i, ret);
        }
    }
    av_packet_free(&pkt);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    return 0;
}
