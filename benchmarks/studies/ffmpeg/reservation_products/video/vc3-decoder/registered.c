/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/imgutils.h"

struct Tape {
    AVCodecParameters *parameters;
    AVPacket **packets;
    int count;
};

static int load(const char *film, int limit, struct Tape *tape)
{
    AVFormatContext *format = NULL;
    if (avformat_open_input(&format, film, NULL, NULL) < 0 ||
        avformat_find_stream_info(format, NULL) < 0)
        return 1;
    int stream = av_find_best_stream(format, AVMEDIA_TYPE_VIDEO, -1, -1, NULL, 0);
    if (stream < 0 || format->streams[stream]->codecpar->codec_id != AV_CODEC_ID_DNXHD)
        return 2;
    tape->parameters = avcodec_parameters_alloc();
    if (avcodec_parameters_copy(tape->parameters, format->streams[stream]->codecpar) < 0)
        return 3;
    tape->packets = calloc(limit, sizeof(*tape->packets));
    AVPacket *packet = av_packet_alloc();
    while (tape->count < limit && av_read_frame(format, packet) >= 0) {
        if (packet->stream_index == stream)
            tape->packets[tape->count++] = av_packet_clone(packet);
        av_packet_unref(packet);
    }
    av_packet_free(&packet);
    avformat_close_input(&format);
    return tape->count ? 0 : 4;
}

static int drain(AVCodecContext *decoder, AVFrame *frame, FILE *output, int *count)
{
    int status;
    while ((status = avcodec_receive_frame(decoder, frame)) >= 0) {
        if (output) {
            int size = av_image_get_buffer_size(frame->format, frame->width, frame->height, 1);
            uint8_t *pixels = av_malloc(size);
            int n = av_image_copy_to_buffer(pixels, size, (const uint8_t *const *)frame->data,
                                            frame->linesize, frame->format, frame->width, frame->height, 1);
            if (n != size || fwrite(pixels, 1, size, output) != (size_t)size)
                return 5;
            av_free(pixels);
        }
        (*count)++;
        av_frame_unref(frame);
    }
    return status == AVERROR(EAGAIN) || status == AVERROR_EOF ? 0 : 6;
}

static int decode(const struct Tape *tape, FILE *out)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_DNXHD);
    AVCodecContext *decoder = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    if (avcodec_parameters_to_context(decoder, tape->parameters) < 0)
        return -1;
    decoder->thread_count = 1;
    if (avcodec_open2(decoder, codec, NULL) < 0)
        return -1;
    int count = 0;
    for (int i = 0; i < tape->count; i++) {
        if (avcodec_send_packet(decoder, tape->packets[i]) < 0 || drain(decoder, frame, out, &count))
            return -1;
    }
    if (avcodec_send_packet(decoder, NULL) < 0 || drain(decoder, frame, out, &count))
        return -1;
    av_frame_free(&frame);
    avcodec_free_context(&decoder);
    return count;
}

static int64_t nanoseconds(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    struct Tape tape = {0};
    int repeats = atoi(argv[3]);
    if (load(argv[1], atoi(argv[2]), &tape) || repeats < 1) return 3;
    FILE *out = strcmp(argv[4], "-") ? fopen(argv[4], "wb") : NULL;
    int warm = decode(&tape, out);
    if (out) fclose(out);
    if (warm <= 0) return 4;
    int frames = 0;
    int64_t start = nanoseconds();
    for (int i = 0; i < repeats; i++) {
        int n = decode(&tape, NULL);
        if (n != warm) return 5;
        frames += n;
    }
    int64_t elapsed = nanoseconds() - start;
    printf("%d %d %" PRId64 "\n", warm, frames, elapsed);
    for (int i = 0; i < tape.count; i++) av_packet_free(&tape.packets[i]);
    free(tape.packets);
    avcodec_parameters_free(&tape.parameters);
    return 0;
}
