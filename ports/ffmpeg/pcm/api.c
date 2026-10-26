/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Public AVCodec fixture. stdin/stdout hold frame planes or packet bytes, in logical order. */
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/mem.h"
#include "libavutil/samplefmt.h"

static void frame_bytes(AVFrame *frame, uint8_t *data, bool from_input)
{
    int planes = av_sample_fmt_is_planar(frame->format) ? frame->ch_layout.nb_channels : 1;
    size_t size = (size_t)frame->nb_samples * (frame->ch_layout.nb_channels / planes)
                  * av_get_bytes_per_sample(frame->format);
    for (int p = 0; p < planes; ++p) {
        if (from_input)
            memcpy(frame->extended_data[p], data + p * size, size);
        else
            fwrite(frame->extended_data[p], 1, size, stdout);
    }
}

int main(int argc, char **argv)
{
    if (argc != 5)
        return 2;
    bool encode = !strcmp(argv[1], "encode");
    const AVCodec *codec = encode ? avcodec_find_encoder_by_name(argv[2]) : avcodec_find_decoder_by_name(argv[2]);
    int channels = atoi(argv[3]), bytes = atoi(argv[4]);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *pkt = av_packet_alloc();
    uint8_t *data = av_malloc(bytes);
    if (!codec || !ctx || !frame || !pkt || !data || fread(data, 1, bytes, stdin) != (size_t)bytes)
        return 2;
    av_log_set_level(AV_LOG_QUIET);
    av_channel_layout_default(&ctx->ch_layout, channels);
    ctx->sample_rate = 48000;
    ctx->time_base = (AVRational){ 1, 48000 };
    const void *formats;
    if (encode) {
        if (avcodec_get_supported_config(ctx, codec, AV_CODEC_CONFIG_SAMPLE_FORMAT, 0, &formats, NULL) < 0)
            return 2;
        ctx->sample_fmt = *(const enum AVSampleFormat *)formats;
    }
    if (avcodec_open2(ctx, codec, NULL) < 0)
        return 2;

    int sent, received, next, n = 0;
    int64_t pts = AV_NOPTS_VALUE;
    if (encode) {
        frame->format = ctx->sample_fmt;
        frame->sample_rate = ctx->sample_rate;
        frame->nb_samples = bytes / (channels * av_get_bytes_per_sample(frame->format));
        frame->pts = 17;
        if (av_channel_layout_copy(&frame->ch_layout, &ctx->ch_layout) < 0 || av_frame_get_buffer(frame, 0) < 0)
            return 2;
        frame_bytes(frame, data, true);
        if (getenv("PCM_API_NARROW_SOURCE")) {
            int planes = av_sample_fmt_is_planar(frame->format) ? channels : 1;
            AVBufferRef *last = av_frame_get_plane_buffer(frame, planes - 1);
            last->size = (frame->extended_data[planes - 1] - last->data) + bytes / planes - 1;
        }
        sent = avcodec_send_frame(ctx, frame);
        received = avcodec_receive_packet(ctx, pkt);
        if (received == 0) {
            n = pkt->duration;
            pts = pkt->pts;
            fwrite(pkt->data, 1, pkt->size, stdout);
        }
        next = avcodec_receive_packet(ctx, pkt);
    } else {
        if (av_new_packet(pkt, bytes + 1) < 0)
            return 2;
        ++pkt->data;
        --pkt->size;
        memcpy(pkt->data, data, bytes);
        pkt->pts = 17;
        sent = avcodec_send_packet(ctx, pkt);
        received = avcodec_receive_frame(ctx, frame);
        if (received == 0) {
            n = frame->nb_samples;
            pts = frame->pts;
            frame_bytes(frame, NULL, false);
        }
        next = avcodec_receive_frame(ctx, frame);
    }
    fprintf(stderr, "PCM_API %d %d %d %d %" PRId64 "\n", sent, received, next, n, pts);
    av_free(data);
    av_packet_free(&pkt);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    return 0;
}
