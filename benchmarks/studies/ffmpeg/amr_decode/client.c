/* Time registered AMR decode on packets already read by libavformat. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/mem.h"

typedef struct {
    AVFormatContext *format;
    const AVCodec *codec;
    AVPacket **packets;
    int stream;
    int count;
} Speech;

typedef struct {
    uint64_t frames;
    uint64_t samples;
    uint64_t bytes;
    uint64_t first_samples;
} Output;

static void check(int status) {
    if (status < 0) {
        fprintf(stderr, "%s\n", av_err2str(status));
        exit(2);
    }
}

static uint64_t now_ns(void) {
    struct timespec time;
#ifdef CLOCK_MONOTONIC_RAW
    clock_gettime(CLOCK_MONOTONIC_RAW, &time);
#else
    clock_gettime(CLOCK_MONOTONIC, &time);
#endif
    return (uint64_t)time.tv_sec * UINT64_C(1000000000) + time.tv_nsec;
}

static Speech read_packets(const char *path) {
    Speech speech = {0};
    check(avformat_open_input(&speech.format, path, NULL, NULL));
    check(avformat_find_stream_info(speech.format, NULL));
    speech.stream = av_find_best_stream(speech.format, AVMEDIA_TYPE_AUDIO, -1, -1, &speech.codec, 0);
    check(speech.stream);
    AVPacket *packet = av_packet_alloc();
    int status;
    while ((status = av_read_frame(speech.format, packet)) >= 0) {
        if (packet->stream_index == speech.stream) {
            speech.packets = av_realloc_array(speech.packets, speech.count + 1, sizeof(*speech.packets));
            speech.packets[speech.count++] = av_packet_clone(packet);
        }
        av_packet_unref(packet);
    }
    av_packet_free(&packet);
    if (status != AVERROR_EOF || speech.count == 0) exit(3);
    return speech;
}

static void receive_frames(AVCodecContext *codec, AVFrame *frame, Output *output) {
    for (;;) {
        int status = avcodec_receive_frame(codec, frame);
        if (status == AVERROR(EAGAIN) || status == AVERROR_EOF) return;
        check(status);
        uint32_t first;
        memcpy(&first, frame->extended_data[0], sizeof(first));
        output->first_samples += first;
        output->frames++;
        output->samples += frame->nb_samples;
        output->bytes += (uint64_t)frame->nb_samples * frame->ch_layout.nb_channels
                       * av_get_bytes_per_sample(frame->format);
        av_frame_unref(frame);
    }
}

static void decode(const Speech *speech, Output *output) {
    AVCodecContext *codec = avcodec_alloc_context3(speech->codec);
    check(avcodec_parameters_to_context(codec, speech->format->streams[speech->stream]->codecpar));
    codec->thread_count = 1;
    check(avcodec_open2(codec, speech->codec, NULL));
    AVFrame *frame = av_frame_alloc();
    for (int i = 0; i < speech->count; i++) {
        check(avcodec_send_packet(codec, speech->packets[i]));
        receive_frames(codec, frame, output);
    }
    check(avcodec_send_packet(codec, NULL));
    receive_frames(codec, frame, output);
    av_frame_free(&frame);
    avcodec_free_context(&codec);
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int passes = atoi(argv[1]);
    av_log_set_level(AV_LOG_ERROR);
    uint64_t start = now_ns();
    Speech speech = read_packets(argv[2]);
    uint64_t loaded = now_ns();
    Output warmup = {0}, timed = {0};
    decode(&speech, &warmup);
    uint64_t ready = now_ns();
    for (int i = 0; i < passes; i++) decode(&speech, &timed);
    uint64_t done = now_ns();
    printf("%d %d %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64
           " %" PRIu64 " %" PRIu64 "\n", speech.count, passes, timed.frames, timed.samples,
           timed.bytes, timed.first_samples, done - ready, loaded - start, ready - loaded);
    for (int i = 0; i < speech.count; i++) av_packet_free(&speech.packets[i]);
    av_free(speech.packets);
    avformat_close_input(&speech.format);
    return 0;
}
