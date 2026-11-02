/* Resident registered FFCodec callback over the author's VADPCM recording. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"

static uint64_t nanoseconds(clockid_t clock) {
    struct timespec t;
    if (clock_gettime(clock, &t)) exit(2);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void read_exact(const char *path, uint8_t *data, size_t n) {
    FILE *f = fopen(path, "rb");
    if (!f || fread(data, 1, n, f) != n || fgetc(f) != EOF) exit(3);
    fclose(f);
}

int main(int argc, char **argv) {
    if (argc != 6) return 1;
    int whole = !strcmp(argv[1], "whole");
    unsigned repeats = strtoul(argv[2], NULL, 10);
    const size_t bytes = whole ? 7227 : 9;
    const size_t samples = bytes / 9 * 16;
    const unsigned count = whole ? 2 : 1;
    uint8_t *raw = malloc(bytes), *gold = malloc(samples * 2);
    const AVCodec *codec = avcodec_find_decoder_by_name("adpcm_n64");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *packets[2] = { av_packet_alloc(), av_packet_alloc() };
    if (!codec || !ctx || !raw || !gold || !frame || !packets[0] || !packets[1]) return 2;
    av_channel_layout_default(&ctx->ch_layout, 1);
    ctx->sample_rate = 22050;
    ctx->thread_count = 1;
    ctx->pkt_timebase = (AVRational){1, 22050};
    ctx->extradata_size = 134;
    ctx->extradata = av_mallocz(134 + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!ctx->extradata) return 2;
    read_exact(argv[3], raw, bytes);
    read_exact(argv[4], ctx->extradata, 134);
    read_exact(argv[5], gold, samples * 2);
    if (avcodec_open2(ctx, codec, NULL) < 0) return 4;
    size_t offset = 0;
    for (unsigned i = 0; i < count; ++i) {
        size_t n = whole && i == 0 ? 4095 : bytes - offset;
        if (av_new_packet(packets[i], n) < 0) return 4;
        memcpy(packets[i]->data, raw + offset, n);
        offset += n;
    }
    uint64_t wall = nanoseconds(CLOCK_MONOTONIC), cpu = nanoseconds(CLOCK_PROCESS_CPUTIME_ID);
    for (unsigned repeat = 0; repeat < repeats; ++repeat) {
        avcodec_flush_buffers(ctx);
        size_t verified = 0;
        for (unsigned i = 0; i < count; ++i) {
            int got = 0;
            int read = ffcodec(codec)->cb.decode(ctx, frame, &got, packets[i]);
            if (read != packets[i]->size || !got || frame->nb_samples != read / 9 * 16) return 5;
            size_t n = frame->nb_samples * 2;
            if (!repeat && memcmp(frame->extended_data[0], gold + verified, n)) return 6;
            verified += n;
            av_frame_unref(frame);
        }
        if (verified != samples * 2) return 6;
    }
    cpu = nanoseconds(CLOCK_PROCESS_CPUTIME_ID) - cpu;
    wall = nanoseconds(CLOCK_MONOTONIC) - wall;
    printf("%u %u %zu %llu %llu\n", repeats, count, samples * 2,
           (unsigned long long)cpu, (unsigned long long)wall);
    av_packet_free(&packets[0]);
    av_packet_free(&packets[1]);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    free(raw);
    free(gold);
    return 0;
}
