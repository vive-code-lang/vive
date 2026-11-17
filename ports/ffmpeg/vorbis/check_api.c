/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/vorbis_parser.h"
#include "libavformat/avformat.h"
#include "libavutil/mem.h"

/* Build the mode suffix in Vorbis wire order, independently of the parser. */
static void bits(uint8_t *p, int *at, int width, uint32_t value)
{
    for (int i = 0; i < width; ++i, ++*at)
        p[*at / 8] |= ((value >> i) & 1) << (*at % 8);
}

static void duration(int count, int pad)
{
    uint8_t extra[512] = {2, 30, 0};
    uint8_t *id = extra + 3, *setup = id + 30;
    memcpy(id, "\1vorbis", 7);
    id[28] = 0xb8;
    id[29] = 1;
    memcpy(setup, "\5vorbis", 7);
    int pos = 64 + pad;
    bits(setup, &pos, 6, count - 1);
    for (int i = 0; i < count; ++i) {
        bits(setup, &pos, 1, !(i % 3));
        bits(setup, &pos, 32, 0);
        bits(setup, &pos, 8, i);
    }
    bits(setup, &pos, 1, 1);
    int size = setup - extra + (pos + 7) / 8;
    AVVorbisParseContext *ctx = av_vorbis_parse_init(extra, size);
    printf("modes %d %d %d\n", count, pad, !!ctx);
    if (!ctx) return;
    for (int i = 0; i < 256; ++i) {
        uint8_t byte = i;
        int flags = 8;
        if (i % 7 == 0) av_vorbis_parse_reset(ctx);
        int flagged = av_vorbis_parse_frame_flags(ctx, &byte, 1, &flags);
        int plain = av_vorbis_parse_frame(ctx, &byte, 1);
        printf("%d %d %d %d\n", i, flagged, flags, plain);
    }
    av_vorbis_parse_free(&ctx);
}

static int shortened(const uint8_t *data, int size)
{
    const AVCodec *codec = avcodec_find_decoder_by_name("vorbis");
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    if (!ctx) return 1;
    ctx->extradata = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!ctx->extradata) {
        avcodec_free_context(&ctx);
        return 1;
    }
    memcpy(ctx->extradata, data, size);
    ctx->extradata_size = size;
    AVVorbisParseContext *parser = av_vorbis_parse_init(ctx->extradata, size);
    int rc = avcodec_open2(ctx, codec, NULL);
    printf("setup %d %d %d\n", size, !!parser, rc);
    if (rc >= 0) avcodec_flush_buffers(ctx);
    av_vorbis_parse_free(&parser);
    avcodec_free_context(&ctx);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    av_log_set_level(AV_LOG_QUIET);
    int counts[] = {1, 2, 3, 4, 7, 32, 33, 63, 64};
    for (unsigned i = 0; i < sizeof(counts)/sizeof(*counts); ++i)
        for (int pad = 0; pad < 8; ++pad)
            duration(counts[i], pad);

    AVFormatContext *fmt = NULL;
    if (avformat_open_input(&fmt, argv[1], NULL, NULL) < 0) return 1;
    const AVCodecParameters *par = fmt->streams[0]->codecpar;
    int size = par->extradata_size;
    int rc = 0;
    for (int i = 0; i <= size; ++i)
        if (i <= 40 || i % 97 == 0 || i >= size - 16)
            rc |= shortened(par->extradata, i);
    avformat_close_input(&fmt);
    return rc;
}
