/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"

int main(int argc, char **argv)
{
    if (argc != 8)
        return 2;
    int w = atoi(argv[2]), h = atoi(argv[3]), flip = atoi(argv[5]);
    enum AVPixelFormat format = av_get_pix_fmt(argv[1]);
    const AVCodec *codec = avcodec_find_encoder(AV_CODEC_ID_QTRLE);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    ctx->pix_fmt = format;
    ctx->width = w;
    ctx->height = h;
    ctx->gop_size = atoi(argv[4]);
    ctx->time_base = (AVRational){1, 11};
    ctx->thread_count = 1;
    int open_status = avcodec_open2(ctx, codec, NULL);
    printf("open %d\n", open_status);
    if (open_status < 0) {
        avcodec_free_context(&ctx);
        return 1;
    }
    int row = av_image_get_linesize(format, w, 0);
    FILE *raw = fopen(argv[6], "rb");
    AVPacket *pkt = av_packet_alloc();
    AVFrame *held = NULL;
    uint8_t *line = malloc(row);
    if (!raw || !pkt || !line)
        abort();
    for (int ordinal = 0;; ++ordinal) {
        int byte = fgetc(raw);
        if (byte == EOF)
            break;
        if (ungetc(byte, raw) == EOF)
            abort();
        int reused = !!held;
        AVFrame *frame = held ? held : av_frame_alloc();
        held = NULL;
        if (!reused) {
            frame->format = format;
            frame->width = w;
            frame->height = h;
            if (av_frame_get_buffer(frame, 32) < 0)
                abort();
            if (flip) {
                frame->data[0] += (ptrdiff_t)(h - 1) * frame->linesize[0];
                frame->linesize[0] = -frame->linesize[0];
            }
        }
        frame->pts = ordinal * 3 + 2;
        for (int y = 0; y < h; ++y) {
            uint8_t *dest = frame->data[0] + (ptrdiff_t)y * frame->linesize[0];
            if (fread(reused ? line : dest, 1, row, raw) != row ||
                (reused && memcmp(line, dest, row)))
                abort();
        }
        if (!reused && format == AV_PIX_FMT_GRAY8) {
            frame->buf[1] = av_buffer_alloc(AVPALETTE_SIZE);
            if (!frame->buf[1])
                abort();
            frame->data[1] = frame->buf[1]->data;
            memset(frame->data[1], ordinal * 31, AVPALETTE_SIZE);
        }
        if (avcodec_send_frame(ctx, frame) < 0 || avcodec_receive_packet(ctx, pkt) < 0)
            return 3;
        int refs = av_buffer_get_ref_count(frame->buf[0]);
        printf("packet %d %" PRId64 " %d %d %d %d\n", ordinal, pkt->pts, !!(pkt->flags & AV_PKT_FLAG_KEY), pkt->size, refs, reused);
        char path[4096];
        snprintf(path, sizeof(path), "%s/%d.qtrle", argv[7], ordinal);
        FILE *file = fopen(path, "wb");
        if (!file || fwrite(pkt->data, 1, pkt->size, file) != (size_t)pkt->size)
            abort();
        fclose(file);
        av_packet_unref(pkt);
        if (ordinal == 0) {
            held = frame;  /* Send this exact AVFrame and pixel allocation again. */
            continue;
        }
        /* Reuse the caller's allocation immediately. The next output still
         * has to refer to the input that was just encoded. */
        if (av_frame_make_writable(frame) < 0)
            abort();
        for (int y = 0; y < h; ++y)
            memset(frame->data[0] + (ptrdiff_t)y * frame->linesize[0], 0x9a, row);
        av_frame_free(&frame);
    }
    free(line);
    av_frame_free(&held);
    fclose(raw);
    if (avcodec_send_frame(ctx, NULL) < 0 || avcodec_receive_packet(ctx, pkt) != AVERROR_EOF)
        return 4;
    av_packet_free(&pkt);
    avcodec_free_context(&ctx);
    return 0;
}
