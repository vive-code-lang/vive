/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/opt.h"

enum { WIDTH = 240, HEIGHT = 180, FRAMES = 36, PACKET = WIDTH * HEIGHT, YUV = PACKET * 3 / 2 };

static int64_t nanos(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t) < 0)
        return -1;
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static int input_frame(AVFrame *frame, FILE *input)
{
    frame->format = AV_PIX_FMT_YUV411P;
    frame->width = WIDTH;
    frame->height = HEIGHT;
    if (av_frame_get_buffer(frame, 32) < 0)
        return -1;
    for (int plane = 0; plane < 3; plane++) {
        int width = plane ? WIDTH / 4 : WIDTH;
        for (int y = 0; y < HEIGHT; y++)
            if (fread(frame->data[plane] + (ptrdiff_t)y * frame->linesize[plane], 1, width, input) != width)
                return -1;
    }
    return 0;
}

int main(int argc, char **argv)
{
    if (argc != 5)
        return 2;
    int encode = !strcmp(argv[1], "encode"), repeats = atoi(argv[2]), dither = atoi(argv[3]);
    if ((!encode && strcmp(argv[1], "decode")) || repeats < 1 || dither < 0 || dither > 2)
        return 2;
    const AVCodec *codec = encode ? avcodec_find_encoder_by_name("cljr") : avcodec_find_decoder_by_name("cljr");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frames[FRAMES] = {0}, *decoded = av_frame_alloc();
    AVPacket *packets[FRAMES] = {0}, *encoded = av_packet_alloc();
    size_t output_size = encode ? PACKET : YUV;
    uint8_t *last = av_malloc(FRAMES * output_size);
    FILE *input = fopen(argv[4], "rb");
    if (!codec || !ctx || !decoded || !encoded || !last || !input)
        return 2;
    ctx->width = WIDTH;
    ctx->height = HEIGHT;
    ctx->time_base = (AVRational){1, 25};
    ctx->thread_count = 1;
    if (encode) {
        ctx->pix_fmt = AV_PIX_FMT_YUV411P;
        if (av_opt_set_int(ctx->priv_data, "dither_type", dither, 0) < 0)
            return 2;
    }
    if (avcodec_open2(ctx, codec, NULL) < 0)
        return 2;
    for (int i = 0; i < FRAMES; i++) {
        if (encode) {
            frames[i] = av_frame_alloc();
            if (!frames[i] || input_frame(frames[i], input) < 0)
                return 2;
        } else {
            packets[i] = av_packet_alloc();
            if (!packets[i] || av_new_packet(packets[i], PACKET) < 0 ||
                fread(packets[i]->data, 1, PACKET, input) != PACKET)
                return 2;
        }
    }
    if (fgetc(input) != EOF || fclose(input))
        return 2;
    int64_t begin = nanos();
    for (int rep = 0; rep < repeats; rep++) {
        for (int i = 0; i < FRAMES; i++) {
            int64_t pts = (int64_t)rep * FRAMES + i;
            if (encode) {
                frames[i]->pts = pts;
                if (avcodec_send_frame(ctx, frames[i]) < 0 || avcodec_receive_packet(ctx, encoded) < 0 ||
                    encoded->size != PACKET)
                    return 2;
                if (rep + 1 == repeats)
                    memcpy(last + i * output_size, encoded->data, output_size);
                av_packet_unref(encoded);
            } else {
                packets[i]->pts = pts;
                if (avcodec_send_packet(ctx, packets[i]) < 0 || avcodec_receive_frame(ctx, decoded) < 0 ||
                    decoded->format != AV_PIX_FMT_YUV411P || decoded->width != WIDTH || decoded->height != HEIGHT)
                    return 2;
                if (rep + 1 == repeats && av_image_copy_to_buffer(last + i * output_size, output_size,
                        (const uint8_t *const *)decoded->data, decoded->linesize, decoded->format,
                        decoded->width, decoded->height, 1) != output_size)
                    return 2;
                av_frame_unref(decoded);
            }
        }
    }
    int64_t end = nanos();
    avcodec_free_context(&ctx);
    for (int i = 0; i < FRAMES; i++) {
        av_packet_free(&packets[i]);
        av_frame_free(&frames[i]);
    }
    av_frame_free(&decoded);
    av_packet_free(&encoded);
    if (begin < 0 || end <= begin || fwrite(last, output_size, FRAMES, stdout) != FRAMES)
        return 2;
    av_free(last);
    fprintf(stderr, "resident_ns=%lld frames=%d\n", (long long)(end - begin), FRAMES * repeats);
    return 0;
}
