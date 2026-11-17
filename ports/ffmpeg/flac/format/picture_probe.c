/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavcodec/avcodec.h"
#include "libavutil/error.h"
#include "libavutil/pixdesc.h"

static void log_errors(void *unused, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_ERROR)
        vfprintf(stderr, format, args);
}

static int audio_packet(AVFormatContext *s, unsigned sequence)
{
    AVPacket *pkt = av_packet_alloc();
    if (!pkt || av_new_packet(pkt, 4) < 0)
        return AVERROR(ENOMEM);
    memcpy(pkt->data, "AUD", 3);
    pkt->data[3] = sequence;
    pkt->stream_index = 0;
    pkt->pts = pkt->dts = sequence;
    int result = av_write_frame(s, pkt);
    av_packet_free(&pkt);
    return result;
}

int main(int argc, char **argv)
{
    if (argc < 3 || (argc - 3) % 7)
        return 2;
    AVFormatContext *s = NULL;
    if (avformat_alloc_output_context2(&s, NULL, "flac", NULL) < 0 ||
        avio_open_dyn_buf(&s->pb) < 0)
        return 3;
    av_log_set_callback(log_errors);
    s->flags |= AVFMT_FLAG_BITEXACT;
    s->metadata_header_padding = 0;
    if (atoi(argv[2]))
        s->error_recognition |= AV_EF_EXPLODE;
    AVStream *audio = avformat_new_stream(s, NULL);
    if (!audio) return 4;
    audio->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    audio->codecpar->codec_id = AV_CODEC_ID_FLAC;
    audio->codecpar->sample_rate = 44100;
    audio->codecpar->bits_per_raw_sample = 16;
    av_channel_layout_default(&audio->codecpar->ch_layout, 2);
    audio->codecpar->extradata_size = 34;
    audio->codecpar->extradata = av_mallocz(34 + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!audio->codecpar->extradata) return 4;
    for (int i = 3; i < argc; i += 7) {
        const AVCodecDescriptor *desc = avcodec_descriptor_get_by_name(argv[i]);
        AVStream *st = avformat_new_stream(s, NULL);
        if (!desc || !st) return 5;
        st->disposition = AV_DISPOSITION_ATTACHED_PIC;
        st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
        st->codecpar->codec_id = desc->id;
        st->codecpar->width = atoi(argv[i + 1]);
        st->codecpar->height = atoi(argv[i + 2]);
        st->codecpar->format = av_get_pix_fmt(argv[i + 3]);
        if (strcmp(argv[i + 4], "-"))
            av_dict_set(&st->metadata, "comment", argv[i + 4], 0);
        if (strcmp(argv[i + 5], "-"))
            av_dict_set(&st->metadata, "title", argv[i + 5], 0);
    }
    int ret = avformat_write_header(s, NULL);
    printf("header %d\n", ret);
    if (ret >= 0) {
        for (int i = 3; i < argc && ret >= 0; i += 7) {
            int size = atoi(argv[i + 6]);
            int audio_ret = audio_packet(s, 1 + (i - 3) / 7);
            printf("audio %d\n", audio_ret);
            if (audio_ret < 0) break;
            /* A declared picture may never receive its first packet. The
             * trailer must flush the buffered audio in that case. */
            if (size == -1) continue;
            AVPacket *packet = av_packet_alloc();
            if (!packet || av_new_packet(packet, size) < 0) return 6;
            packet->stream_index = 1 + (i - 3) / 7;
            packet->pts = packet->dts = 0;
            for (int k = 0; k < size; k++)
                packet->data[k] = (k * 73u + packet->stream_index) & 255;
            ret = av_write_frame(s, packet);
            printf("packet %d %d\n", packet->stream_index, ret);
            av_packet_free(&packet);
        }
        if (ret >= 0)
            printf("last audio %d\n", audio_packet(s, 255));
        printf("trailer %d\n", av_write_trailer(s));
    }
    uint8_t *bytes = NULL;
    int size = avio_close_dyn_buf(s->pb, &bytes);
    s->pb = NULL;
    FILE *out = fopen(argv[1], "wb");
    if (!out || size < 0 || fwrite(bytes, 1, size, out) != (size_t)size ||
        fclose(out))
        return 7;
    av_free(bytes);
    avformat_free_context(s);
    return 0;
}
