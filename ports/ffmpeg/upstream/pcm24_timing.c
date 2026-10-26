/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <libavcodec/avcodec.h>

#define CORPUS_SAMPLES 327680

static void require(int condition, const char *operation)
{
    if (!condition) { fprintf(stderr, "failed: %s\n", operation); exit(1); }
}

static uint64_t now(void)
{
    struct timespec t;
    require(clock_gettime(CLOCK_MONOTONIC, &t) == 0, "monotonic clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

static uint32_t sample(unsigned i)
{
    uint32_t x = (i + 1u) * UINT32_C(0x9e3779b9);
    x ^= x >> 16;
    return x * UINT32_C(0x85ebca6b);
}

int main(int argc, char **argv)
{
    if (argc != 4) return 2;
    int encode = !strcmp(argv[1], "encode"), n = atoi(argv[2]), cycles = atoi(argv[3]);
    require((encode || !strcmp(argv[1], "decode")) && n > 0 && CORPUS_SAMPLES % n == 0 &&
            cycles > 0, "mode/packet size/cycles");
    const AVCodec *codec = encode ? avcodec_find_encoder(AV_CODEC_ID_PCM_S24BE) :
                                    avcodec_find_decoder(AV_CODEC_ID_PCM_S24BE);
    require(codec != NULL, "registered PCM S24BE codec");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    require(ctx != NULL, "codec context");
    av_channel_layout_default(&ctx->ch_layout, 1);
    ctx->sample_fmt = AV_SAMPLE_FMT_S32;
    ctx->sample_rate = 48000;
    ctx->time_base = (AVRational){1,48000};
    ctx->thread_count = 1;
    require(avcodec_open2(ctx,codec,NULL) == 0, "open codec");
    int count = CORPUS_SAMPLES / n;
    AVFrame **frames = calloc(count, sizeof(*frames)), *frame = av_frame_alloc();
    AVPacket **packets = calloc(count, sizeof(*packets)), *pkt = av_packet_alloc();
    require(frames && packets && frame && pkt, "allocate corpus");
    for (int i = 0; i < count; ++i) {
        if (encode) {
            AVFrame *f = frames[i] = av_frame_alloc();
            require(f != NULL, "allocate input frame");
            f->format = AV_SAMPLE_FMT_S32;
            f->sample_rate = ctx->sample_rate;
            f->nb_samples = n;
            f->pts = (int64_t)i*n;
            av_channel_layout_default(&f->ch_layout, 1);
            require(av_frame_get_buffer(f,0) == 0, "input samples");
            for (int j = 0; j < n; ++j) {
                uint32_t word = sample((unsigned)i*n+j);
                memcpy(f->data[0]+4*j, &word, sizeof(word));
            }
        } else {
            AVPacket *p = packets[i] = av_packet_alloc();
            require(p && av_new_packet(p,3*n) == 0, "input packet");
            for (int j = 0; j < n; ++j) {
                uint32_t word = sample((unsigned)i*n+j);
                p->data[3*j] = word >> 24;
                p->data[3*j+1] = word >> 16;
                p->data[3*j+2] = word >> 8;
            }
        }
    }
    uint64_t begin = 0;
    for (int pass = 0; pass <= cycles; ++pass) {
        if (pass == 1) begin = now();
        for (int i = 0; i < count; ++i) {
            if (encode) {
                require(avcodec_send_frame(ctx,frames[i]) == 0 &&
                        avcodec_receive_packet(ctx,pkt) == 0 && pkt->size == 3*n, "encode one packet");
                if (!pass) {
                    for (int j = 0; j < n; ++j) {
                        uint32_t word = sample((unsigned)i*n+j);
                        require(pkt->data[3*j] == (uint8_t)(word>>24) &&
                                pkt->data[3*j+1] == (uint8_t)(word>>16) &&
                                pkt->data[3*j+2] == (uint8_t)(word>>8), "encoded corpus");
                    }
                }
                av_packet_unref(pkt);
            } else {
                require(avcodec_send_packet(ctx,packets[i]) == 0 &&
                        avcodec_receive_frame(ctx,frame) == 0 && frame->nb_samples == n, "decode one frame");
                if (!pass) {
                    for (int j = 0; j < n; ++j) {
                        uint32_t word;
                        memcpy(&word, frame->data[0]+4*j, sizeof(word));
                        require(word == (sample((unsigned)i*n+j) & UINT32_C(0xffffff00)), "decoded corpus");
                    }
                }
                av_frame_unref(frame);
            }
        }
    }
    uint64_t elapsed = now()-begin;
    printf("%" PRIu64 " %" PRIu64 " %d\n",elapsed,(uint64_t)cycles*count,CORPUS_SAMPLES);
    for (int i = 0; i < count; ++i) { av_frame_free(&frames[i]); av_packet_free(&packets[i]); }
    free(frames); free(packets);
    av_packet_free(&pkt); av_frame_free(&frame); avcodec_free_context(&ctx);
    return 0;
}
