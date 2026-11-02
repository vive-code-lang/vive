/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <valgrind/callgrind.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/intreadwrite.h"

static void number(int64_t value)
{
    uint8_t buf[8];
    AV_WL64(buf, value);
    fwrite(buf, 1, sizeof(buf), stdout);
}

static void record(AVFrame *frame)
{
    number(frame->pts);
    number(frame->nb_samples);
    number(frame->ch_layout.nb_channels);
    for (int i = 0; i < frame->ch_layout.nb_channels; i++)
        fwrite(frame->extended_data[i], 2, frame->nb_samples, stdout);
}

/* Only the two original resident AVCodec operations are collected. AVFormat
 * reads and the complete retained sample witness run outside collection. */
static int send_codec(AVCodecContext *codec, AVPacket *pkt)
{
    CALLGRIND_TOGGLE_COLLECT;
    int ret = avcodec_send_packet(codec, pkt);
    CALLGRIND_TOGGLE_COLLECT;
    return ret;
}

static int receive_codec(AVCodecContext *codec, AVFrame *frame)
{
    CALLGRIND_TOGGLE_COLLECT;
    int ret = avcodec_receive_frame(codec, frame);
    CALLGRIND_TOGGLE_COLLECT;
    return ret;
}

int main(int argc, char **argv)
{
    AVFormatContext *fmt = NULL;
    AVCodecContext *codec = NULL;
    const AVCodec *decoder;
    AVFrame *frame = av_frame_alloc(), *held = NULL;
    AVPacket *pkt = av_packet_alloc();
    int stream, ret, frames = 0;
    if (argc != 2 || !frame || !pkt || avformat_open_input(&fmt, argv[1], NULL, NULL) < 0)
        return 1;
    if (avformat_find_stream_info(fmt, NULL) < 0 ||
        (stream = av_find_best_stream(fmt, AVMEDIA_TYPE_AUDIO, -1, -1, &decoder, 0)) < 0)
        return 2;
    codec = avcodec_alloc_context3(decoder);
    if (!codec || avcodec_parameters_to_context(codec, fmt->streams[stream]->codecpar) < 0 ||
        avcodec_open2(codec, decoder, NULL) < 0)
        return 3;
    CALLGRIND_ZERO_STATS;
    for (;;) {
        ret = av_read_frame(fmt, pkt);
        if (ret >= 0 && pkt->stream_index != stream) {
            av_packet_unref(pkt);
            continue;
        }
        if (send_codec(codec, ret < 0 ? NULL : pkt) < 0)
            return 4;
        av_packet_unref(pkt);
        while ((ret = receive_codec(codec, frame)) >= 0) {
            if (!held && !(held = av_frame_clone(frame)))
                return 5;
            frames++;
            record(frame);
            av_frame_unref(frame);
        }
        if (ret == AVERROR_EOF)
            break;
        if (ret != AVERROR(EAGAIN))
            return 6;
    }
    av_packet_free(&pkt);
    av_frame_free(&frame);
    avcodec_free_context(&codec);
    avformat_close_input(&fmt);
    if (!held)
        return 7;
    number(frames);
    number(av_buffer_get_ref_count(held->buf[0]));
    record(held);
    av_frame_free(&held);
    return ferror(stdout) ? 8 : 0;
}
