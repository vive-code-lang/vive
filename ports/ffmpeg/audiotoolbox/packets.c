/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/samplefmt.h"

static int refuse;

static int acquire(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    if (refuse) { refuse = 0; return AVERROR(ENOMEM); }
    return avcodec_default_get_buffer2(ctx, frame, flags);
}

static void number(int64_t value)
{
    uint8_t bytes[8];
    AV_WL64(bytes, value);
    fwrite(bytes, 1, sizeof(bytes), stdout);
}

static void observe(AVFrame *frame)
{
    number(frame->pts);
    number(frame->format);
    number(frame->sample_rate);
    number(frame->ch_layout.nb_channels);
    number(frame->nb_samples);
    number(frame->flags);
    size_t bytes = (size_t)frame->nb_samples * frame->ch_layout.nb_channels
                 * av_get_bytes_per_sample(frame->format);
    fwrite(frame->data[0], 1, bytes, stdout);
}

int main(int argc, char **argv)
{
    if (argc != 5) return 1;
    av_log_set_level(AV_LOG_QUIET);
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[1]);
    AVFormatContext *input = NULL;
    if (!codec || avformat_open_input(&input, argv[2], NULL, NULL) < 0) return 1;
    avformat_find_stream_info(input, NULL);
    int stream = av_find_best_stream(input, AVMEDIA_TYPE_AUDIO, -1, -1, NULL, 0);
    if (stream < 0) return 2;
    AVPacket *pkt = av_packet_alloc();
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    if (avcodec_parameters_to_context(ctx, input->streams[stream]->codecpar) < 0) return 3;
    ctx->pkt_timebase = input->streams[stream]->time_base;
    ctx->bits_per_raw_sample = atoi(argv[3]);
    ctx->get_buffer2 = acquire;
    ctx->thread_count = 1;
    int side = atoi(argv[4]);
    uint8_t *extra = NULL;
    size_t extra_size = 0;
    if (side) {
        extra = ctx->extradata;
        extra_size = ctx->extradata_size;
        ctx->extradata = NULL;
        ctx->extradata_size = 0;
        ctx->sample_rate = 0;
        av_channel_layout_uninit(&ctx->ch_layout);
    }
    int ret = avcodec_open2(ctx, codec, NULL);
    number(ret);
    if (ret >= 0) {
        int ordinal = 0;
        while (ordinal < 21 && av_read_frame(input, pkt) >= 0) {
            if (pkt->stream_index != stream) { av_packet_unref(pkt); continue; }
            if (side && !ordinal && extra_size) {
                uint8_t *data = av_packet_new_side_data(pkt, AV_PKT_DATA_NEW_EXTRADATA, extra_size);
                if (!data) return 4;
                memcpy(data, extra, extra_size);
            }
            if (ordinal == 12) avcodec_flush_buffers(ctx);
            refuse = ordinal == 6;
            if (ordinal == 8) pkt->size /= 2;
            number(avcodec_send_packet(ctx, pkt));
            av_packet_unref(pkt);
            while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
                observe(frame);
                if (!held && !(held = av_frame_clone(frame))) return 5;
                av_frame_unref(frame);
            }
            number(ret);
            ordinal++;
        }
        number(avcodec_send_packet(ctx, NULL));
        while ((ret = avcodec_receive_frame(ctx, frame)) >= 0) {
            observe(frame);
            av_frame_unref(frame);
        }
        number(ret);
    }
    avcodec_free_context(&ctx);
    avformat_close_input(&input);
    if (held) { observe(held); av_frame_free(&held); }
    av_free(extra);
    av_packet_free(&pkt);
    av_frame_free(&frame);
    return ferror(stdout) != 0;
}
