/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/samplefmt.h"

static uint64_t now(clockid_t clock) {
    struct timespec time;
    if (clock_gettime(clock, &time)) exit(2);
    return (uint64_t)time.tv_sec * 1000000000 + time.tv_nsec;
}

static const uint8_t *sample(const AVFrame *frame, int n, int ch, int width) {
    if (av_sample_fmt_is_planar(frame->format))
        return frame->extended_data[ch] + n * width;
    return frame->extended_data[0] + (n * frame->ch_layout.nb_channels + ch) * width;
}

static uint64_t witness(const AVFrame *frame, int width) {
    uint64_t sum = 0;
    for (int ch = 0; ch < frame->ch_layout.nb_channels; ch++) {
        const uint8_t *first = sample(frame, 0, ch, width);
        const uint8_t *last = sample(frame, frame->nb_samples - 1, ch, width);
        sum += width == 2 ? AV_RL16(first) : AV_RL32(first);
        sum += width == 2 ? AV_RL16(last) : AV_RL32(last);
    }
    return sum;
}

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    const int output = !strcmp(argv[1], "pcm");
    const int width = !strcmp(argv[4], "s16") ? 2 : 4;
    const int repeat = atoi(argv[5]);
    FILE *batch = fopen(argv[2], "rb"), *info = fopen(argv[3], "rb");
    if (!batch || !info || repeat < 1) return 3;
    AVPacket **packets = NULL;
    size_t count = 0;
    uint8_t size[4];
    while (fread(size, 1, sizeof(size), batch) == sizeof(size)) {
        int length = AV_RL32(size);
        AVPacket *packet = av_packet_alloc();
        if (!packet || av_new_packet(packet, length) < 0 ||
            fread(packet->data, 1, length, batch) != (size_t)length) return 4;
        packets = av_realloc_array(packets, count + 1, sizeof(*packets));
        if (!packets) return 5;
        packets[count++] = packet;
    }
    fclose(batch);
    const AVCodec *decoder = avcodec_find_decoder(AV_CODEC_ID_FLAC);
    AVCodecContext *ctx = avcodec_alloc_context3(decoder);
    AVFrame *frame = av_frame_alloc();
    if (!decoder || !ctx || !frame) return 6;
    ctx->thread_count = 1;
    ctx->extradata_size = 34;
    ctx->extradata = av_mallocz(34 + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!ctx->extradata || fread(ctx->extradata, 1, 34, info) != 34) return 7;
    fclose(info);
    if (avcodec_open2(ctx, decoder, NULL) < 0) return 8;
    uint64_t frames = 0, samples = 0, digest = 0;
    uint64_t wall = now(CLOCK_MONOTONIC), cpu = now(CLOCK_PROCESS_CPUTIME_ID);
    for (int r = 0; r < repeat; r++) {
        for (size_t i = 0; i < count; i++) {
            if (avcodec_send_packet(ctx, packets[i]) < 0) return 9;
            int status;
            while ((status = avcodec_receive_frame(ctx, frame)) >= 0) {
                if (av_get_bytes_per_sample(frame->format) != width) return 10;
                frames++;
                samples += frame->nb_samples;
                digest += witness(frame, width);
                if (output) {
                    for (int n = 0; n < frame->nb_samples; n++)
                        for (int ch = 0; ch < frame->ch_layout.nb_channels; ch++)
                            if (fwrite(sample(frame, n, ch, width), width, 1, stdout) != 1) return 11;
                }
                av_frame_unref(frame);
            }
            if (status != AVERROR(EAGAIN)) return 12;
        }
    }
    wall = now(CLOCK_MONOTONIC) - wall;
    cpu = now(CLOCK_PROCESS_CPUTIME_ID) - cpu;
    if (!output)
        printf("{\"operation_ns\":%" PRIu64 ",\"operation_cpu_ns\":%" PRIu64
               ",\"frames\":%" PRIu64 ",\"samples\":%" PRIu64 ",\"digest\":%" PRIu64 "}\n",
               wall, cpu, frames, samples, digest);
    for (size_t i = 0; i < count; i++) av_packet_free(&packets[i]);
    av_free(packets);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    return frames != count * repeat;
}
