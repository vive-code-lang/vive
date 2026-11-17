/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"

enum { NEGATIVE = 1, SKIP = 2, RESET = 4, REFUSE = 8 };
typedef struct { uint32_t flags, size; } Request;
typedef struct { int32_t status, format, width, height, allocations, message, size; } Result;
typedef struct { int flags, allocations; } Access;
static char diagnostic[128];

static void capture(void *ctx, int level, const char *fmt, va_list args)
{
    if (!strncmp(fmt, "missing ", 8) || !strncmp(fmt, "unsupported/invalid ", 20) ||
        !strncmp(fmt, "invalid number of colors", 24))
        vsnprintf(diagnostic, sizeof(diagnostic), fmt, args);
}

static int get_frame(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    Access *access = ctx->opaque;
    access->allocations++;
    if (access->flags & REFUSE)
        return AVERROR(ENOMEM);
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret >= 0 && (access->flags & NEGATIVE)) {
        frame->data[0] += (ptrdiff_t)(frame->height - 1) * frame->linesize[0];
        frame->linesize[0] = -frame->linesize[0];
    }
    return ret;
}

int main(void)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_XPM);
    AVCodecContext *ctx = NULL;
    AVFrame *frame = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    Access access = { 0 };
    Request req;
    if (!codec || !frame || !packet) return 1;
    av_log_set_callback(capture);
    while (fread(&req, sizeof(req), 1, stdin) == 1) {
        if (!ctx || (req.flags & RESET)) {
            avcodec_free_context(&ctx);
            ctx = avcodec_alloc_context3(codec);
            if (!ctx) return 1;
            ctx->thread_count = 1;
            ctx->get_buffer2 = get_frame;
            ctx->opaque = &access;
            if (avcodec_open2(ctx, codec, NULL) < 0) return 1;
        }
        diagnostic[0] = 0;
        access.flags = req.flags;
        access.allocations = 0;
        ctx->skip_frame = req.flags & SKIP ? AVDISCARD_ALL : AVDISCARD_DEFAULT;
        if (av_new_packet(packet, req.size) < 0 || fread(packet->data, 1, req.size, stdin) != req.size)
            return 1;
        int ret = avcodec_send_packet(ctx, packet);
        if (ret >= 0) ret = avcodec_receive_frame(ctx, frame);
        Result result = { ret, ctx->pix_fmt, ctx->width, ctx->height, access.allocations, strlen(diagnostic),
                          ret >= 0 ? frame->width * frame->height * 4 : 0 };
        fwrite(&result, sizeof(result), 1, stdout);
        fwrite(diagnostic, 1, result.message, stdout);
        if (ret >= 0)
            for (int y = 0; y < frame->height; y++)
                fwrite(frame->data[0] + (ptrdiff_t)y * frame->linesize[0], 1, frame->width * 4, stdout);
        av_frame_unref(frame);
        av_packet_unref(packet);
    }
    av_packet_free(&packet);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    return ferror(stdin) || ferror(stdout);
}
