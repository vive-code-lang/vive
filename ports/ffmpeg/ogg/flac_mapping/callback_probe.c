/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavformat/internal.h"
#include "libavformat/oggdec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

static void hex(const uint8_t *data, size_t size)
{
    for (size_t i = 0; i < size; ++i)
        printf("%02x", data[i]);
}

int main(void)
{
    AVFormatContext *s = avformat_alloc_context();
    if (!s || !avformat_new_stream(s, NULL))
        return 2;
    AVStream *st = avformat_new_stream(s, NULL);
    if (!st)
        return 2;
    struct ogg_stream streams[2] = {0};
    struct ogg stream = { .streams = streams, .nstreams = 2 };
    struct ogg_stream *os = &streams[1];
    s->priv_data = &stream;
    uint8_t head[8];
    while (fread(head, 1, sizeof(head), stdin) == sizeof(head)) {
        unsigned n = AV_RB32(head + 4);
        os->pstart = head[2];
        os->psize = n;
        os->bufsize = os->pstart + n + AV_INPUT_BUFFER_PADDING_SIZE;
        os->buf = av_mallocz(os->bufsize);
        if (!os->buf || fread(os->buf + os->pstart, 1, n, stdin) != n)
            return 3;
        if (!n)
            os->buf[os->pstart] = head[3];
        if (head[1])
            av_max_alloc(1);
        int ret = head[0] == 'l' ? ff_old_flac_codec.header(s, 1) :
                  head[0] == 'h' ? ff_flac_codec.header(s, 1) : ff_flac_codec.packet(s, 1);
        av_max_alloc(SIZE_MAX);
        printf("%c %d %d %d %d %d %d/%d %d ", head[0], ret, st->codecpar->codec_type,
               st->codecpar->codec_id, (int)ffstream(st)->need_parsing, st->pts_wrap_bits,
               st->time_base.num, st->time_base.den, st->event_flags);
        hex(st->codecpar->extradata, st->codecpar->extradata_size);
        printf(" %d:", os->new_metadata != NULL);
        hex(os->new_metadata, os->new_metadata_size);
        const AVDictionaryEntry *tag = NULL;
        while ((tag = av_dict_iterate(st->metadata, tag))) {
            putchar(' ');
            hex((const uint8_t *)tag->key, strlen(tag->key));
            putchar('=');
            hex((const uint8_t *)tag->value, strlen(tag->value));
        }
        putchar('\n');
        av_freep(&os->buf);
    }
    s->priv_data = NULL;
    av_freep(&os->new_metadata);
    avformat_free_context(s);
    return ferror(stdin) || ferror(stdout);
}
