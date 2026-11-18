/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavformat/avformat.h"
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"

static int frames(AVCodecContext *dec, AVFrame *frame)
{
    int ret;
    while ((ret = avcodec_receive_frame(dec, frame)) >= 0) {
        uint8_t header[16];
        if (frame->format != AV_SAMPLE_FMT_FLTP) return AVERROR_INVALIDDATA;
        AV_WL32(header, frame->nb_samples);
        AV_WL32(header+4, frame->ch_layout.nb_channels);
        AV_WL64(header+8, frame->pts);
        fwrite(header, 1, sizeof(header), stdout);
        for (int ch = 0; ch < frame->ch_layout.nb_channels; ch++)
            fwrite(frame->extended_data[ch], sizeof(float), frame->nb_samples, stdout);
        av_frame_unref(frame);
    }
    return ret == AVERROR(EAGAIN) || ret == AVERROR_EOF ? 0 : ret;
}

int main(int argc, char **argv)
{
    AVFormatContext *fmt = NULL;
    AVCodecContext *dec;
    AVPacket *pkt = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    const AVCodec *codec;
    int stream, ret;
    if (argc != 2 || !pkt || !frame) return 1;
    if (avformat_open_input(&fmt, argv[1], NULL, NULL) < 0 || avformat_find_stream_info(fmt, NULL) < 0) return 2;
    for (stream = 0; stream < fmt->nb_streams; stream++)
        if (fmt->streams[stream]->codecpar->codec_type == AVMEDIA_TYPE_AUDIO) break;
    if (stream == fmt->nb_streams) return 3;
    codec = avcodec_find_decoder(fmt->streams[stream]->codecpar->codec_id);
    if (!codec || !(dec = avcodec_alloc_context3(codec))) return 3;
    if (avcodec_parameters_to_context(dec, fmt->streams[stream]->codecpar) < 0) return 4;
    if ((ret = avcodec_open2(dec, codec, NULL)) < 0) {
        fprintf(stderr, "avcodec_open2 returned %d\n", ret);
        return 4;
    }
    while ((ret = av_read_frame(fmt, pkt)) >= 0) {
        if (pkt->stream_index == stream && (avcodec_send_packet(dec, pkt) < 0 || frames(dec, frame) < 0)) return 5;
        av_packet_unref(pkt);
    }
    if (ret != AVERROR_EOF || avcodec_send_packet(dec, NULL) < 0 || frames(dec, frame) < 0) return 6;
    av_frame_free(&frame);
    av_packet_free(&pkt);
    avcodec_free_context(&dec);
    avformat_close_input(&fmt);
    return !!ferror(stdout);
}
