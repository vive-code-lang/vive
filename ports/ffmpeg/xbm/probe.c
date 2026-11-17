/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/log.h"

enum { NEGATIVE = 1, SKIP = 2, REFUSE = 4 };
typedef struct { uint32_t encode, width, height, flags, bytes; } Request;
typedef struct { int32_t status, format, width, height, acquired, bytes, diagnostic; } Result;
typedef struct { int flags, acquired; } Access;
static char diagnostic[64];

static void capture(void *ctx, int level, const char *format, va_list args)
{
    if (!strncmp(format, "Unexpected data at ", 19))
        vsnprintf(diagnostic, sizeof(diagnostic), format, args);
}

static void flip(AVFrame *frame)
{
    frame->data[0] += (frame->height - 1) * (ptrdiff_t)frame->linesize[0];
    frame->linesize[0] = -frame->linesize[0];
}

static int get_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    Access *access = ctx->opaque;
    access->acquired++;
    if (access->flags & REFUSE)
        return AVERROR(ENOMEM);
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret >= 0 && (access->flags & NEGATIVE))
        flip(frame);
    return ret;
}

static int run(Request req, const uint8_t *data)
{
    const AVCodec *codec = req.encode ? avcodec_find_encoder(AV_CODEC_ID_XBM) : avcodec_find_decoder(AV_CODEC_ID_XBM);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    Access access = { req.flags, 0 };
    if (!codec || !ctx || !frame || !packet)
        return 1;
    ctx->thread_count = 1;
    ctx->opaque = &access;
    if (req.encode) {
        ctx->width = frame->width = req.width;
        ctx->height = frame->height = req.height;
        ctx->pix_fmt = frame->format = AV_PIX_FMT_MONOWHITE;
        ctx->time_base = (AVRational){1, 25};
    } else {
        ctx->get_buffer2 = get_buffer;
        ctx->skip_frame = (req.flags & SKIP) ? AVDISCARD_ALL : AVDISCARD_DEFAULT;
    }
    int ret = avcodec_open2(ctx, codec, NULL);
    if (ret >= 0 && req.encode) {
        int width = (req.width + 7) / 8;
        ret = av_frame_get_buffer(frame, 32);
        if (ret < 0 || (size_t)width * req.height != req.bytes)
            return 1;
        if (req.flags & NEGATIVE)
            flip(frame);
        for (int y = 0; y < frame->height; y++)
            memcpy(frame->data[0] + (ptrdiff_t)y * frame->linesize[0], data + y * width, width);
        ret = avcodec_send_frame(ctx, frame);
        if (ret >= 0) ret = avcodec_receive_packet(ctx, packet);
    } else if (ret >= 0) {
        if (av_new_packet(packet, req.bytes) < 0)
            return 1;
        memcpy(packet->data, data, req.bytes);
        ret = avcodec_send_packet(ctx, packet);
        if (ret >= 0) ret = avcodec_receive_frame(ctx, frame);
    }
    const int row = (frame->width + 7) / 8;
    Result result = { ret, ctx->pix_fmt, ctx->width, ctx->height, access.acquired,
                      ret < 0 ? 0 : req.encode ? packet->size : row * frame->height, strlen(diagnostic) };
    fwrite(&result, sizeof(result), 1, stdout);
    fwrite(diagnostic, result.diagnostic, 1, stdout);
    if (ret >= 0) {
        if (req.encode) fwrite(packet->data, 1, packet->size, stdout);
        else for (int y = 0; y < frame->height; y++)
            fwrite(frame->data[0] + (ptrdiff_t)y * frame->linesize[0], 1, row, stdout);
    }
    av_frame_free(&frame);
    av_packet_free(&packet);
    avcodec_free_context(&ctx);
    return ferror(stdout);
}

int main(void)
{
    av_log_set_callback(capture);
    Request req;
    while (fread(&req, sizeof(req), 1, stdin) == 1) {
        uint8_t *input = malloc(req.bytes + 1);
        if (!input || fread(input, 1, req.bytes, stdin) != req.bytes)
            return 1;
        diagnostic[0] = 0;
        int ret = run(req, input);
        free(input);
        if (ret) return ret;
    }
    return ferror(stdin);
}
