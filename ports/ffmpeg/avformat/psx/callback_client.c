/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Observe callback return values, including the last VPK channel read. */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavutil/adler32.h"
#include "libavutil/mem.h"

typedef struct Fault {
    FILE *file;
    long offset;
} Fault;

static int read_until_error(void *opaque, uint8_t *buf, int count)
{
    Fault *source = opaque;
    long left = source->offset - ftell(source->file);
    if (left <= 0)
        return AVERROR(EIO);
    size_t n = fread(buf, 1, FFMIN(count, left), source->file);
    return n ? (int)n : AVERROR_EOF;
}

static int read_packet(const FFInputFormat *demux, AVFormatContext *s, AVPacket *p)
{
    int ret = demux->read_packet(s, p);
    printf("packet %d size %d flags %d stream %d pos %"PRId64" bytes %08"PRIx32"\n",
           ret, p->size, p->flags, p->stream_index, p->pos,
           av_adler32_update(1, p->data, p->size));
    av_packet_unref(p);
    return ret;
}

int main(int argc, char **argv)
{
    if (argc != 4)
        return 1;
    const AVInputFormat *format = av_find_input_format(argv[1]);
    const FFInputFormat *demux = ffifmt(format);
    FILE *file = fopen(argv[2], "rb");
    AVFormatContext *s = avformat_alloc_context();
    AVPacket *packet = av_packet_alloc();
    AVIOContext *io = NULL;
    uint8_t head[64];
    int size = fread(head, 1, sizeof(head), file);
    for (int prefix = 0; prefix <= size; prefix++) {
        uint8_t padded[sizeof(head) + AVPROBE_PADDING_SIZE] = { 0 };
        AVProbeData p = { .filename = argv[2], .buf = padded, .buf_size = prefix };
        memcpy(padded, head, prefix);
        printf("probe %d %d\n", prefix, demux->read_probe(&p));
    }
    rewind(file);
    int inject = argv[3][0] >= '0' && argv[3][0] <= '9';
    Fault fault = { file, inject ? atol(argv[3]) : 0 };
    if (inject)
        io = avio_alloc_context(av_malloc(128), 128, 0, &fault, read_until_error, NULL, NULL);
    else if (avio_open(&io, argv[2], AVIO_FLAG_READ) < 0)
        return 2;
    s->pb = io;
    s->url = av_strdup(argv[2]);
    s->iformat = format;
    s->priv_data = av_mallocz(demux->priv_data_size);
    if (!strcmp(argv[3], "nomem"))
        av_max_alloc(1);
    int ret = demux->read_header(s);
    av_max_alloc(INT_MAX);
    printf("header %d\n", ret);
    if (ret == 0) {
        while (read_packet(demux, s, packet) >= 0) {}
        if (demux->read_seek && !inject) {
            const int64_t positions[] = { 0, 27, 56, 112, 168, -1, -112 };
            for (int i = 0; i < FF_ARRAY_ELEMS(positions); i++) {
                ret = demux->read_seek(s, 0, positions[i], AVSEEK_FLAG_BACKWARD);
                printf("seek %"PRId64" result %d offset %"PRId64"\n", positions[i], ret, avio_tell(io));
                if (ret >= 0)
                    read_packet(demux, s, packet);
            }
        }
    }
    s->pb = NULL;
    avformat_free_context(s);
    av_packet_free(&packet);
    if (inject) {
        av_freep(&io->buffer);
        avio_context_free(&io);
    } else {
        avio_closep(&io);
    }
    fclose(file);
    return 0;
}
