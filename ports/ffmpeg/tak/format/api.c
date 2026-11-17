/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/packet.h"
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

typedef struct {
    uint8_t *bytes;
    int len, pos, quantum, error_at;
} Memory;

static int allocation, refused, stream_fault, packet_fault, alive, freed;
static void **owned;
static size_t tracked;

void *tak_test_malloc(size_t size)
{
    void *p = ++allocation == refused ? NULL : av_malloc(size);
    fprintf(stderr, "ALLOC %d %zu %d\n", allocation, size, !!p);
    if (p) {
        void **next = realloc(owned, (tracked + 1) * sizeof(*owned));
        if (!next) abort();
        owned = next;
        owned[tracked++] = p;
        alive++;
    }
    return p;
}

void tak_test_freep(void *location)
{
    void *p;
    memcpy(&p, location, sizeof(p));
    for (size_t i = 0; p && i < tracked; i++) {
        if (p == owned[i]) {
            owned[i] = NULL;
            alive--;
            freed++;
            break;
        }
    }
    av_freep(location);
}

AVStream *tak_test_new_stream(AVFormatContext *ctx, const AVCodec *codec)
{
    return stream_fault ? NULL : avformat_new_stream(ctx, codec);
}

int tak_test_packet(AVIOContext *pb, AVPacket *p, int size)
{
    if (packet_fault)
        return AVERROR(EIO);
    return av_get_packet(pb, p, size);
}

static int read_mem(void *opaque, uint8_t *dst, int size)
{
    Memory *m = opaque;
    if (m->error_at >= 0 && m->pos >= m->error_at)
        return AVERROR(EIO);
    int count = FFMIN(size, FFMIN(m->quantum, m->len - m->pos));
    if (m->error_at >= 0)
        count = FFMIN(count, m->error_at - m->pos);
    if (!count)
        return AVERROR_EOF;
    memcpy(dst, m->bytes + m->pos, count);
    m->pos += count;
    return count;
}

static int64_t seek_mem(void *opaque, int64_t at, int whence)
{
    Memory *m = opaque;
    whence &= ~AVSEEK_FORCE;
    if (whence == AVSEEK_SIZE)
        return m->len;
    if (whence == SEEK_CUR)
        at += m->pos;
    else if (whence == SEEK_END)
        at += m->len;
    if (at < 0 || at > m->len)
        return AVERROR(EIO);
    m->pos = at;
    return at;
}

static void log_line(void *opaque, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_VERBOSE) {
        fputs("LOG ", stderr);
        vfprintf(stderr, fmt, args);
    }
}

static void emit(const uint8_t *data, size_t count)
{
    uint8_t n[4];
    AV_WB32(n, count);
    fwrite(n, 1, sizeof(n), stdout);
    if (count)
        fwrite(data, 1, count, stdout);
}

int main(int argc, char **argv)
{
    if (argc != 9) return 2;
    const int direct = !strcmp(argv[1], "direct");
    int seekable = atoi(argv[2]), explode = atoi(argv[3]), raw = atoi(argv[4]);
    Memory source = { .quantum=atoi(argv[5]), .error_at=atoi(argv[6]) };
    const char *fault = argv[7];
    int budget = atoi(argv[8]);
    if (!strncmp(fault, "alloc", 5))
        refused = atoi(fault + 5);
    stream_fault = !strcmp(fault, "stream");
    packet_fault = !strcmp(fault, "packet");
    uint8_t len[4];
    if (fread(len,1,4,stdin) != 4) return 2;
    source.len = AV_RB32(len);
    source.bytes = av_mallocz((size_t)source.len + AVPROBE_PADDING_SIZE);
    if (!source.bytes || fread(source.bytes,1,source.len,stdin) != (size_t)source.len) return 2;
    const AVInputFormat *format = av_find_input_format("tak");
    if (!format) return 2;
    AVProbeData probe = { .filename="test.bin", .buf=source.bytes, .buf_size=source.len };
    fprintf(stderr, "PROBE %d\n", ffifmt(format)->read_probe(&probe));
    AVIOContext *io = avio_alloc_context(av_malloc(257), 257, 0, &source, read_mem, NULL,
                                         seekable ? seek_mem : NULL);
    AVFormatContext *s = avformat_alloc_context();
    AVPacket *p = av_packet_alloc(), *held = av_packet_alloc();
    if (!io || !s || !p || !held) return 2;
    s->pb = io;
    s->flags |= AVFMT_FLAG_CUSTOM_IO | AVFMT_FLAG_NOPARSE | AVFMT_FLAG_NOFILLIN;
    if (explode)
        s->error_recognition |= AV_EF_EXPLODE;
    av_log_set_callback(log_line);
    AVDictionary *options = NULL;
    if (raw > 0)
        av_dict_set_int(&options, "raw_packet_size", raw, 0);
    int rc = avformat_open_input(&s, NULL, format, &options);
    av_dict_free(&options);
    fprintf(stderr, "OPEN %d\n", rc);
    if (rc >= 0) {
        AVStream *st = s->streams[0];
        AVCodecParameters *par = st->codecpar;
        fprintf(stderr, "STREAM %d %d %d %d %d %"PRId64" %"PRId64" %d/%d %d %d\n", par->codec_id,
                par->sample_rate, par->bits_per_coded_sample, par->ch_layout.nb_channels,
                par->ch_layout.order, st->duration, st->start_time, st->time_base.num, st->time_base.den,
                ffstream(st)->need_parsing, par->extradata_size);
        emit(par->extradata, par->extradata_size);
        const AVDictionaryEntry *item = NULL;
        while ((item = av_dict_iterate(s->metadata, item)))
            fprintf(stderr, "TAG %s=%s\n", item->key, item->value);
        for (int i=0; i<budget; i++) {
            rc = direct ? ffifmt(format)->read_packet(s, p) : av_read_frame(s, p);
            fprintf(stderr, "PACKET %d %d %"PRId64" %d %d %d\n",
                    rc, p->size, p->pos, p->stream_index, p->flags, !!p->buf);
            if (rc >= 0 && p->size) {
                emit(p->data, p->size);
                if (!held->buf && av_packet_ref(held, p) < 0) return 2;
            }
            av_packet_unref(p);
            if (rc < 0) break;
        }
    }
    avformat_close_input(&s);
    if (held->buf)
        emit(held->data, held->size);
    fprintf(stderr, "RELEASE %d %d %d\n", allocation, freed, alive);
    av_packet_free(&p);
    av_packet_free(&held);
    av_freep(&io->buffer);
    avio_context_free(&io);
    av_free(source.bytes);
    free(owned);
    return alive != 0;
}
