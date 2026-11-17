/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/apetag.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

typedef struct TagFile {
    const uint8_t *data;
    int64_t size, pos;
    int deny_seek, read_error;
} TagFile;

static int read_bytes(void *raw, uint8_t *dst, int size)
{
    TagFile *f = raw;
    int count = FFMIN(FFMIN(f->size - f->pos, size), 67);
    if (count <= 0)
        return f->read_error ? AVERROR(EIO) : AVERROR_EOF;
    memcpy(dst, f->data + f->pos, count);
    f->pos += count;
    return count;
}
static int64_t seek_file(void *raw, int64_t offset, int whence)
{
    TagFile *f = raw;
    whence &= ~AVSEEK_FORCE;
    if (whence == AVSEEK_SIZE)
        return f->size;
    if (f->deny_seek)
        return AVERROR(EIO);
    int64_t pos = offset + (whence == SEEK_SET ? 0 : whence == SEEK_END ? f->size : f->pos);
    if (pos < 0 || pos > f->size)
        return AVERROR(EINVAL);
    return f->pos = pos;
}
static void emit(const uint8_t *src, int size)
{
    uint8_t prefix[4];
    AV_WB32(prefix, size);
    fwrite(prefix, 1, 4, stdout);
    if (size)
        fwrite(src, 1, size, stdout);
}
static void dictionary(AVDictionary *dict)
{
    const AVDictionaryEntry *e = NULL;
    printf("dict %d\n", av_dict_count(dict));
    while ((e = av_dict_iterate(dict, e))) {
        emit((const uint8_t *)e->key, strlen(e->key));
        emit((const uint8_t *)e->value, strlen(e->value));
    }
}
static void parse(AVFormatContext *s, const uint8_t *data, int n, const char *mode)
{
    TagFile f = { .data = data, .size = n, .deny_seek = !strcmp(mode, "deny"), .read_error = !strcmp(mode, "error") };
    s->pb = avio_alloc_context(av_malloc(47), 47, 0, &f, read_bytes, NULL,
                               strcmp(mode, "pipe") ? seek_file : NULL);
    if (!strcmp(mode, "nomem")) av_max_alloc(1);
    int64_t offset = ff_ape_parse_tag(s);
    if (!strcmp(mode, "nomem")) av_max_alloc(SIZE_MAX);
    printf("offset %"PRId64" io %"PRId64" streams %u\n", offset, avio_tell(s->pb), s->nb_streams);
    dictionary(s->metadata);
    for (unsigned i = 0; i < s->nb_streams; ++i) {
        AVStream *st = s->streams[i];
        printf("stream %d %d %d\n", st->codecpar->codec_type, st->codecpar->codec_id, st->disposition);
        dictionary(st->metadata);
        emit(st->codecpar->extradata, st->codecpar->extradata_size);
        emit(st->attached_pic.data, st->attached_pic.size);
    }
    av_freep(&s->pb->buffer);
    avio_context_free(&s->pb);
}
static void write_tag(AVFormatContext *s, const uint8_t *record, int n, const char *mode)
{
    const uint8_t *end = record + n;
    for (const uint8_t *p = record; p < end;) {
        const char *key = (const char *)p;
        const char *value = key + strlen(key) + 1;
        av_dict_set(&s->metadata, key, value, 0);
        p = (const uint8_t *)value + strlen(value) + 1;
    }
    if (avio_open_dyn_buf(&s->pb) < 0) abort();
    if (!strcmp(mode, "nomem")) av_max_alloc(1);
    int rc = ff_ape_write_tag(s);
    if (!strcmp(mode, "nomem")) av_max_alloc(SIZE_MAX);
    uint8_t *buf;
    int size = avio_close_dyn_buf(s->pb, &buf);
    s->pb = NULL;
    printf("write %d\n", rc);
    emit(buf, size);
    av_free(buf);
    dictionary(s->metadata);
}
int main(int argc, char **argv)
{
    uint8_t length[4];
    if (argc != 3) return 2;
    av_log_set_level(AV_LOG_QUIET);
    while (fread(length, 1, 4, stdin) == 4) {
        int n = AV_RB32(length);
        uint8_t *data = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!data || fread(data, 1, n, stdin) != (size_t)n) return 1;
        uint8_t *original = av_memdup(data, FFMAX(n, 1));
        AVFormatContext *s = avformat_alloc_context();
        if (!strcmp(argv[1], "read"))
            parse(s, data, n, argv[2]);
        else
            write_tag(s, data, n, argv[2]);
        if (memcmp(data, original, n)) abort();
        av_free(original);
        av_free(data);
        avformat_free_context(s);
    }
    return 0;
}
