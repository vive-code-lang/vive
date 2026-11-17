/* SPDX-License-Identifier: MIT */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/defs.h"
#include "libavformat/avformat.h"
#include "libavformat/oggdec.h"
#include "libavutil/dict.h"
#include "libavutil/intreadwrite.h"

static void log_message(void *ctx, int level, const char *message, va_list args)
{
    if (level <= AV_LOG_INFO) vfprintf(stderr, message, args);
}

static void string_bytes(const char *s)
{
    for (; *s; s++) printf("%02x", (unsigned char)*s);
}

static void dictionary(const AVDictionary *m)
{
    const AVDictionaryEntry *e = NULL;
    while ((e = av_dict_iterate(m, e))) {
        string_bytes(e->key);
        putchar('=');
        string_bytes(e->value);
        putchar('\n');
    }
}

int main(void)
{
    unsigned index = 0;
    uint8_t header[5];
    av_log_set_callback(log_message);
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        unsigned n = AV_RL32(header);
        size_t extent = n + AV_INPUT_BUFFER_PADDING_SIZE;
        uint8_t *buf = av_malloc(extent), *saved = av_malloc(extent);
        AVFormatContext *s = avformat_alloc_context();
        AVStream *st = s ? avformat_new_stream(s, NULL) : NULL;
        if (!buf || !saved || !st || fread(buf, 1, n, stdin) != n) return 1;
        memset(buf + n, 0xa7, AV_INPUT_BUFFER_PADDING_SIZE);
        memcpy(saved, buf, extent);
        av_dict_set(&st->metadata, "seed", "initial", 0);
        int result = header[4] == 2 ? ff_vorbis_stream_comment(s, st, buf, n) :
                     ff_vorbis_comment(s, &st->metadata, buf, n, header[4]);
        printf("case %u %d %d %u %u\n", index++, result, st->event_flags,
               s->nb_chapters, s->nb_streams);
        dictionary(st->metadata);
        for (unsigned i = 0; i < s->nb_chapters; i++) {
            AVChapter *ch = s->chapters[i];
            printf("chapter %" PRId64 " %" PRId64 " %" PRId64 "\n", ch->id, ch->start, ch->end);
            dictionary(ch->metadata);
        }
        for (unsigned i = 1; i < s->nb_streams; i++) {
            AVStream *pic = s->streams[i];
            printf("picture %d %d %d %d\n", pic->codecpar->codec_id, pic->codecpar->width,
                   pic->codecpar->height, pic->attached_pic.size);
            dictionary(pic->metadata);
        }
        if (memcmp(saved, buf, extent)) return 2;
        av_free(saved);
        av_free(buf);
        avformat_free_context(s);
    }
    return ferror(stdin) || ferror(stdout);
}
