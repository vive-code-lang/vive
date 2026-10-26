/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"

/* Exercise the codec's real retained reference, including AVFrame copy-on-write.
 * Each success writes visible display rows in order for the independent oracle. */
static int bottom_up(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    int ret = avcodec_default_get_buffer2(ctx, frame, flags);
    if (ret < 0)
        return ret;
    frame->data[0] += (ptrdiff_t)(frame->height - 1) * frame->linesize[0];
    frame->linesize[0] = -frame->linesize[0];
    return 0;
}

static AVPacket *packet(const char *dir, const char *name)
{
    char path[4096];
    snprintf(path, sizeof(path), "%s/%s.pkt", dir, name);
    FILE *f = fopen(path, "rb");
    if (!f)
        abort();
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    rewind(f);
    AVPacket *pkt = av_packet_alloc();
    if (!pkt || n < 0 || n > INT_MAX || av_new_packet(pkt, (int)n) < 0 ||
        fread(pkt->data, 1, n, f) != (size_t)n)
        abort();
    fclose(f);
    snprintf(path, sizeof(path), "%s/%s.pal", dir, name);
    f = fopen(path, "rb");
    if (f) {
        uint8_t *pal = av_packet_new_side_data(pkt, AV_PKT_DATA_PALETTE, AVPALETTE_SIZE);
        if (!pal || fread(pal, 1, AVPALETTE_SIZE, f) != AVPALETTE_SIZE)
            abort();
        fclose(f);
    }
    return pkt;
}

static int consume(AVCodecContext *ctx, const char *dir, const char *name, AVFrame *out)
{
    AVPacket *pkt = packet(dir, name);
    int ret = avcodec_send_packet(ctx, pkt);
    av_packet_free(&pkt);
    return ret < 0 ? ret : avcodec_receive_frame(ctx, out);
}

static void save(const char *dir, const char *name, const AVFrame *f, int extended)
{
    char path[4096];
    snprintf(path, sizeof(path), "%s/%s.%s", dir, name, extended ? "frame" : "rgb");
    FILE *out = fopen(path, "wb");
    int row = av_image_get_linesize(f->format, f->width, 0);
    if (!out || row <= 0)
        abort();
    for (int y = 0; y < f->height; ++y)
        if (fwrite(f->data[0] + (ptrdiff_t)y*f->linesize[0], 1, row, out) != (size_t)row)
            abort();
    if (f->format == AV_PIX_FMT_PAL8 && fwrite(f->data[1], 1, AVPALETTE_SIZE, out) != AVPALETTE_SIZE)
        abort();
    fclose(out);
}

int main(int argc, char **argv)
{
    if (argc != 5 && argc != 6)
        return 2;
    int extended = argc == 6;
    const char *dir = argv[1];
    int strict = atoi(argv[2]), inverted = atoi(argv[3]), width = atoi(argv[4]);
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_QTRLE);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    if (!ctx)
        return 2;
    ctx->width = width;
    ctx->height = 4;
    ctx->bits_per_coded_sample = extended ? atoi(argv[5]) : 24;
    ctx->thread_count = 1;
    if (inverted)
        ctx->get_buffer2 = bottom_up;
    if (avcodec_open2(ctx, codec, NULL) < 0)
        return 2;

    const char *names[] = {"duplicate","delta","key","delta","duplicate","bad","duplicate","follow","key2",
                           "palette-only","short-palette","duplicate"};
    const char *outputs[] = {"initial-duplicate","initial-delta","key","delta","duplicate","bad",
                             "after-bad","follow","key2","palette-only","short-palette","after-palette"};
    AVFrame *frames[12] = {0};
    int count = extended ? 12 : 9;
    for (int i = strict ? 0 : 2; i < count; ++i) {
        frames[i] = av_frame_alloc();
        if (!frames[i])
            abort();
        int status = consume(ctx, dir, names[i], frames[i]);
        printf("%s %d\n", outputs[i], status);
        if (strict && (i < 2 || i == 5)) {
            if (status != AVERROR_INVALIDDATA)
                return 3;
            continue;
        }
        if (status < 0)
            return 4;
        save(dir, outputs[i], frames[i], extended);
    }
    if (frames[2]->data[0] == frames[3]->data[0] || frames[3]->data[0] != frames[4]->data[0] ||
        (strict && frames[3]->data[0] != frames[6]->data[0]))
        return 5;
    save(dir, "held-key", frames[2], extended);
    save(dir, "held-delta", frames[3], extended);
    if (extended)
        save(dir, "held-key2", frames[8], extended);
    for (int i = 0; i < count; ++i)
        av_frame_free(&frames[i]);
    avcodec_free_context(&ctx);
    return 0;
}
