/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/defs.h"
#include "libavutil/mem.h"
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavformat/flac_picture.h"

static int picture(char **args)
{
    AVFormatContext *s = avformat_alloc_context();
    int size = atoi(args[1]);
    uint8_t *owner = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (avio_open(&s->pb, args[0], AVIO_FLAG_READ) < 0 || !owner ||
        (size && avio_read(s->pb, owner, size) != size))
        return 1;
    s->error_recognition = atoi(args[2]) ? AV_EF_EXPLODE : 0;
    s->strict_std_compliance = atoi(args[4]);
    if (atoi(args[5]))
        av_max_alloc(atoi(args[5]));
    int ret = ff_flac_parse_picture(s, &owner, size, atoi(args[3]));
    av_max_alloc(SIZE_MAX);
    printf("picture %d retained=%d streams=%u at=%"PRId64"\n", ret, !!owner, s->nb_streams, avio_tell(s->pb));
    if (owner)
        fwrite(owner, 1, size, stdout);
    for (unsigned i = 0; i < s->nb_streams; i++) {
        AVStream *st = s->streams[i];
        const AVDictionaryEntry *title = av_dict_get(st->metadata, "title", NULL, 0);
        const AVDictionaryEntry *comment = av_dict_get(st->metadata, "comment", NULL, 0);
        printf("stream %d %d %d %d %s %s\n", st->codecpar->codec_id, st->codecpar->width,
               st->codecpar->height, st->attached_pic.size, title ? title->value : "",
               comment ? comment->value : "");
        if (st->attached_pic.data)
            fwrite(st->attached_pic.data, 1, st->attached_pic.size + AV_INPUT_BUFFER_PADDING_SIZE, stdout);
    }
    av_free(owner);
    avio_closep(&s->pb);
    avformat_free_context(s);
    return 0;
}

/* Exercise the registered score and timestamp callbacks without the probe or
 * seek fallback of the public avformat_open_input/av_seek_frame APIs. */
int main(int argc, char **argv)
{
    if (argc == 8 && !strcmp(argv[1], "--picture"))
        return picture(argv + 2);
    const AVInputFormat *fmt = av_find_input_format("flac");
    const FFInputFormat *flac = ffifmt(fmt);
    if (argc == 1) {
        uint8_t data[32 + AVPROBE_PADDING_SIZE] = { 255, 248 };
        AVProbeData p = { .buf = data, .buf_size = 4 };
        for (unsigned i = 0; i < 65536; i++) {
            data[2] = i >> 8;
            data[3] = i;
            putchar(flac->read_probe(&p));
        }
        memcpy(data, "fLaC\0\0\0\x22\0\x10\0\x20", 12);
        for (unsigned i = 0; i <= 21; i++) {
            p.buf_size = i;
            putchar(flac->read_probe(&p));
        }
        return 0;
    }
    AVFormatContext *s = avformat_alloc_context();
    s->flags |= AVFMT_FLAG_FAST_SEEK;
    int ret = avformat_open_input(&s, argv[1], fmt, NULL);
    printf("open %d\n", ret);
    if (ret < 0)
        return 0;
    ret = avformat_find_stream_info(s, NULL);
    printf("info %d\n", ret);
    if (ret >= 0) {
        AVStream *st = s->streams[0];
        int count = avformat_index_get_entries_count(st);
        for (int i = 0; i < count; i++) {
            const AVIndexEntry *e = avformat_index_get_entry(st, i);
            printf("entry %"PRId64" %"PRId64"\n", e->pos, e->timestamp);
        }
        int64_t size = avio_size(s->pb);
        for (int i = 0; i < 5; i++) {
            int64_t at = i == 4 ? size : size * i / 4;
            int64_t stamp = flac->read_timestamp(s, 0, &at, size);
            printf("scan %"PRId64" %"PRId64"\n", at, stamp);
        }
        for (int i = -1; i <= 8; i++) {
            ret = flac->read_seek(s, 0, i * 1024, AVSEEK_FLAG_BACKWARD);
            printf("seek %d %"PRId64"\n", ret, avio_tell(s->pb));
        }
    }
    avformat_close_input(&s);
    return 0;
}
