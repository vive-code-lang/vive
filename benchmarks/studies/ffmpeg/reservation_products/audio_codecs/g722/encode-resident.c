#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"

static uint64_t ns(clockid_t id)
{
    struct timespec time;
    clock_gettime(id, &time);
    return (uint64_t)time.tv_sec * 1000000000 + time.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 7)
        return 2;
    unsigned samples = strtoul(argv[1], NULL, 10);
    unsigned count = strtoul(argv[2], NULL, 10);
    unsigned depth = strtoul(argv[3], NULL, 10);
    unsigned repeats = strtoul(argv[4], NULL, 10);
    FILE *speech = fopen(argv[5], "rb");
    FILE *gold = fopen(argv[6], "rb");
    const AVCodec *codec = avcodec_find_encoder_by_name("g722");
    AVFrame *frames[4] = { 0 };
    AVPacket *packet = av_packet_alloc();
    uint64_t cpu = 0, wall = 0, received = 0;
    if (!codec || !speech || !gold || !packet || !count || count > 4)
        return 2;
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned i = 0; i < count; ++i) {
        AVFrame *f = frames[i] = av_frame_alloc();
        if (!f)
            return 3;
        f->nb_samples = samples;
        f->sample_rate = 16000;
        f->format = AV_SAMPLE_FMT_S16;
        f->pts = (int64_t)i * samples;
        av_channel_layout_default(&f->ch_layout, 1);
        if (av_frame_get_buffer(f, 0) < 0 || fread(f->data[0], 2, samples, speech) != samples)
            return 3;
        for (unsigned j = 0; j < samples; ++j)
            ((int16_t *)f->data[0])[j] = AV_RL16(f->data[0] + 2 * j);
    }
    for (unsigned round = 0; round <= repeats; ++round) {
        AVCodecContext *c = avcodec_alloc_context3(codec);
        if (!c)
            return 4;
        c->sample_rate = 16000;
        c->time_base = (AVRational){1, 16000};
        c->sample_fmt = AV_SAMPLE_FMT_S16;
        c->frame_size = samples;
        c->thread_count = 1;
        c->trellis = depth;
        av_channel_layout_default(&c->ch_layout, 1);
        if (avcodec_open2(c, codec, NULL) < 0)
            return 4;
        uint64_t w0 = 0, c0 = 0;
        if (round) {
            w0 = ns(CLOCK_MONOTONIC);
            c0 = ns(CLOCK_PROCESS_CPUTIME_ID);
        }
        for (unsigned i = 0; i < count; ++i) {
            if (avcodec_send_frame(c, frames[i]) < 0 || avcodec_receive_packet(c, packet) < 0 ||
                packet->size != (int)samples / 2)
                return 5;
            if (!round) {
                uint8_t expected[160];
                size_t n = packet->size;
                if (n > sizeof(expected) || fread(expected, 1, n, gold) != n || memcmp(expected, packet->data, n))
                    return 6;
                received += n;
            }
            av_packet_unref(packet);
        }
        if (round) {
            cpu += ns(CLOCK_PROCESS_CPUTIME_ID) - c0;
            wall += ns(CLOCK_MONOTONIC) - w0;
        }
        avcodec_free_context(&c);
    }
    if (fgetc(gold) != EOF)
        return 6;
    for (unsigned i = 0; i < count; ++i)
        av_frame_free(&frames[i]);
    av_packet_free(&packet);
    fclose(speech);
    fclose(gold);
    printf("%u %u %llu %llu %llu\n", repeats, count, (unsigned long long)received,
           (unsigned long long)cpu, (unsigned long long)wall);
    return 0;
}
