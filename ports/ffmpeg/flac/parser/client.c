/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Exercise the public parser API one demuxer fragment at a time. */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

typedef struct Trace {
    AVCodecParserContext *parser;
    AVCodecContext *codec;
    FILE *packets;
    int flags;
    unsigned seeded_layout;
    int64_t pos;
} Trace;

static void diagnostic(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        fprintf(stderr, "%d ", level);
        vfprintf(stderr, format, args);
    }
}

static int reopen(Trace *t, int new_codec)
{
    if (t->parser)
        av_parser_close(t->parser);
    if (new_codec) {
        avcodec_free_context(&t->codec);
        t->codec = avcodec_alloc_context3(NULL);
        if (!t->codec)
            return 0;
        t->codec->codec_id = AV_CODEC_ID_FLAC;
        if (t->seeded_layout) {
            t->codec->sample_rate = 32000;
            if (t->seeded_layout == 1)
                av_channel_layout_from_mask(&t->codec->ch_layout, AV_CH_LAYOUT_STEREO_DOWNMIX);
            else
                t->codec->ch_layout = (AVChannelLayout){ .order = AV_CHANNEL_ORDER_UNSPEC,
                                                        .nb_channels = 2 };
        }
    }
    t->parser = av_parser_init(AV_CODEC_ID_FLAC);
    if (!t->parser)
        return 0;
    t->parser->flags = t->flags;
    t->pos = 0;
    return 1;
}

static int parse(Trace *t, const uint8_t *data, int size, int64_t pts, int *length)
{
    AVCodecParserContext *p = t->parser;
    uint8_t *out;
    int64_t dts = pts == AV_NOPTS_VALUE ? pts : pts - 7;
    int used = av_parser_parse2(p, t->codec, &out, length, data, size, pts, dts, t->pos);
    printf("%"PRId64" %d %d %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64
           " %d %d %d %"PRIu64" %"PRId64"\n",
           t->pos, size, used, *length, p->duration, p->pts, p->dts,
           p->frame_offset, p->next_frame_offset, t->codec->sample_rate,
           t->codec->ch_layout.nb_channels, t->codec->ch_layout.order,
           t->codec->ch_layout.order == AV_CHANNEL_ORDER_NATIVE ? t->codec->ch_layout.u.mask : 0,
           p->offset);
    if (*length && fwrite(out, 1, *length, t->packets) != (size_t)*length)
        return -1;
    t->pos += used;
    return used;
}

int main(int argc, char **argv)
{
    if (argc != 4)
        return 2;
    av_log_set_callback(diagnostic);
    FILE *input = fopen(argv[2], "rb");
    Trace t = { .packets = fopen(argv[3], "wb") };
    unsigned modes = strtoul(argv[1], NULL, 10);
    t.seeded_layout = modes >> 2;
    t.flags = (modes & 1 ? PARSER_FLAG_COMPLETE_FRAMES : 0) |
              (modes & 2 ? PARSER_FLAG_USE_CODEC_TS : 0);
    if (!input || !t.packets || !reopen(&t, 1))
        return 3;
    uint8_t tag[4], *buf = NULL;
    unsigned allocated = 0, record = 0;
    while (fread(tag, 1, 4, input) == 4) {
        uint32_t size = AV_RB32(tag);
        if (size == UINT32_MAX || size == UINT32_MAX - 1) {
            if (!reopen(&t, size == UINT32_MAX))
                return 3;
            puts(size == UINT32_MAX ? "reopen" : "seek");
            continue;
        }
        int length;
        if (!size) {
            do {
                if (parse(&t, NULL, 0, AV_NOPTS_VALUE, &length) < 0)
                    return 4;
            } while (length);
            continue;
        }
        av_fast_padded_malloc(&buf, &allocated, size);
        if (!buf || fread(buf, 1, size, input) != size)
            return 5;
        int64_t pts = record++ % 3 ? AV_NOPTS_VALUE : 100000 + t.pos * 3;
        unsigned at = 0;
        while (at < size) {
            int used = parse(&t, buf + at, size - at, pts, &length);
            if (used < 0 || (unsigned)used > size - at || (!used && !length)) {
                fprintf(stderr, "parser made no progress at %"PRId64"\n", t.pos);
                return 6;
            }
            at += used;
            pts = AV_NOPTS_VALUE;
        }
    }
    av_free(buf);
    av_parser_close(t.parser);
    avcodec_free_context(&t.codec);
    return ferror(input) || fclose(t.packets) || fclose(input);
}
