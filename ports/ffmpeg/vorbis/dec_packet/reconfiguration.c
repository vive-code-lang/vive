/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <string.h>
#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#include <libavutil/md5.h>

/* Trace the public result of sending one packet, including native float PCM. */
static void submit(AVCodecContext *decoder, const char *name, const uint8_t *bytes, int size)
{
    AVPacket *pkt = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    int status;

    av_new_packet(pkt, size);
    memcpy(pkt->data, bytes, size);
    status = avcodec_send_packet(decoder, pkt);
    printf("%s send %d\n", name, status);
    while ((status = avcodec_receive_frame(decoder, frame)) == 0) {
        printf("frame %d %d %d", frame->nb_samples, frame->sample_rate, frame->ch_layout.nb_channels);
        for (int c = 0; c < frame->ch_layout.nb_channels; c++) {
            uint8_t digest[16];
            av_md5_sum(digest, frame->extended_data[c], frame->nb_samples * sizeof(float));
            putchar(' ');
            for (int i = 0; i < 16; i++)
                printf("%02x", digest[i]);
        }
        putchar('\n');
        av_frame_unref(frame);
    }
    printf("receive %d\n", status);
    av_frame_free(&frame);
    av_packet_free(&pkt);
}

int main(int argc, char **argv)
{
    AVFormatContext *fmt = NULL;
    const AVCodec *codec = avcodec_find_decoder_by_name("vorbis");
    AVCodecContext *decoder;
    AVPacket *pkt;
    const uint8_t *header[3], *p;
    int sizes[3] = { 0 }, stream, count = 0;
    const uint8_t bad_audio[] = { 7, 0, 0, 0, 0, 0, 0, 0, 0 };
    const uint8_t bad_id[] = { 1, 'n', 'o', 'n', 'b', 'i', 's', 0 };

    if (argc != 2 || avformat_open_input(&fmt, argv[1], NULL, NULL) < 0)
        return 1;
    stream = av_find_best_stream(fmt, AVMEDIA_TYPE_AUDIO, -1, -1, NULL, 0);
    if (stream < 0)
        return 2;
    decoder = avcodec_alloc_context3(codec);
    if (avcodec_parameters_to_context(decoder, fmt->streams[stream]->codecpar) < 0 ||
        avcodec_open2(decoder, codec, NULL) < 0)
        return 3;

    /* Split the three Xiph-laced headers supplied by the Ogg demuxer. */
    p = decoder->extradata;
    if (*p++ != 2)
        return 4;
    for (int k = 0; k < 2; k++) {
        unsigned octet;
        do {
            octet = *p++;
            sizes[k] += octet;
        } while (octet == 255);
    }
    header[0] = p;
    header[1] = p + sizes[0];
    header[2] = header[1] + sizes[1];
    sizes[2] = decoder->extradata_size - (header[2] - decoder->extradata);

    submit(decoder, "new-id", header[0], sizes[0]);
    submit(decoder, "comments", header[1], sizes[1]);
    submit(decoder, "audio-before-setup", bad_audio, sizeof(bad_audio));
    submit(decoder, "setup", header[2], sizes[2]);
    submit(decoder, "invalid-audio-type", bad_audio, sizeof(bad_audio));

    pkt = av_packet_alloc();
    while (count < 7 && av_read_frame(fmt, pkt) >= 0) {
        if (pkt->stream_index == stream) {
            submit(decoder, "audio", pkt->data, pkt->size);
            count++;
        }
        av_packet_unref(pkt);
    }
    avcodec_flush_buffers(decoder);
    submit(decoder, "bad-id", bad_id, sizeof(bad_id));
    avcodec_free_context(&decoder);
    avformat_close_input(&fmt);
    av_packet_free(&pkt);
    return count == 7 ? 0 : 5;
}
