/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/isom.h"
#include "libavutil/common.h"
#include "libavutil/error.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

typedef struct Source {
    const uint8_t *wire;
    int size, at, chunk, fail;
    const int *published;
} Source;

static int read_bytes(void *ctx, uint8_t *out, int n)
{
    Source *s = ctx;
    printf("get %d %d %d\n", s->at, n, *s->published);
    if (s->fail >= 0 && s->at >= s->fail)
        return AVERROR(EIO);
    n = FFMIN(n, FFMIN(s->size - s->at, s->chunk));
    if (s->fail >= 0)
        n = FFMIN(n, s->fail - s->at);
    if (!n)
        return AVERROR_EOF;
    memcpy(out, s->wire + s->at, n);
    s->at += n;
    return n;
}

static void trace(void *ctx, int level, const char *format, va_list args)
{
    if (level > AV_LOG_TRACE)
        return;
    fputs("log ", stdout);
    vprintf(format, args);
}

static void descriptor(int role, unsigned serial, const uint8_t *data, int size, int chunk, int fail,
                       int keep_id, int initial, size_t alloc_limit)
{
    int field = -901, result = 0;
    Source bytes = { data, size, 0, chunk, fail, &field };
    AVFormatContext *f = avformat_alloc_context();
    AVIOContext *pb = avio_alloc_context(av_malloc(7), 7, 0, &bytes, read_bytes, NULL, NULL);
    int streams = role == 4 ? (int)(serial % 3) : 1;
    printf("case %d %u %d %d %d %d %d %zu\n", role, serial, size, chunk, fail, keep_id, initial, alloc_limit);
    for (int i = 0; i < streams; ++i) {
        AVStream *st = avformat_new_stream(f, NULL);
        st->codecpar->codec_id = initial;
        st->codecpar->sample_rate = 12001 + i;
        st->codecpar->bit_rate = INT64_C(7000000000) + i;
        av_channel_layout_default(&st->codecpar->ch_layout, 2);
        st->codecpar->extradata = av_mallocz(AV_INPUT_BUFFER_PADDING_SIZE + 3);
        st->codecpar->extradata_size = 3;
        memcpy(st->codecpar->extradata, "old", 3);
    }
    av_max_alloc(alloc_limit);
    switch (role) {
    case 0: result = ff_mp4_read_descr_len(pb); break;
    case 1: result = ff_mp4_read_descr(f, pb, &field); break;
    case 2: ff_mp4_parse_es_descr(pb, keep_id ? &field : NULL); break;
    case 3: result = ff_mp4_read_dec_config_descr(f, f->streams[0], pb); break;
    case 4: result = ff_mov_read_esds(f, pb); break;
    }
    av_max_alloc(SIZE_MAX);
    printf("end %d %d %"PRId64" %d %d\n", result, field, avio_tell(pb), pb->error, pb->eof_reached);
    for (int i = 0; i < streams; ++i) {
        AVCodecParameters *p = f->streams[i]->codecpar;
        printf("stream %d %d %d %d %"PRId64" %d %d ", i, p->codec_id, p->ch_layout.order,
               p->ch_layout.nb_channels, p->bit_rate, p->sample_rate, p->extradata_size);
        if (p->extradata)
            for (int j = 0; j < p->extradata_size; ++j)
                printf("%02x", p->extradata[j]);
        puts("");
    }
    av_freep(&pb->buffer);
    avio_context_free(&pb);
    avformat_free_context(f);
}

/* AudioSpecificConfig, decoder-specific and ES descriptors are built from
 * emitted wire fields so truncation and cursor positions vary independently. */
static int audio(uint8_t *buf, int object, int index, int ch)
{
    unsigned bits = object < 32 ? object : 31;
    unsigned width = 5;
    if (object >= 32) {
        bits = (bits << 6) | (object - 32);
        width += 6;
    }
    bits = (bits << 8) | (index << 4) | ch;
    width += 8;
    bits <<= 32 - width;
    AV_WB32(buf, bits);
    return 4;
}

static int config(uint8_t *buf, int object, int tag, int n, int aot, int index, int channels)
{
    buf[0] = object;
    buf[1] = 0x15;
    buf[2] = 0; buf[3] = 0x12; buf[4] = 0;
    AV_WB32(buf + 5, 320000);
    AV_WB32(buf + 9, 0xe1234567);
    buf[13] = tag;
    buf[14] = n;
    memset(buf + 15, 0, 32);
    audio(buf + 15, aot, index, channels);
    return 15 + n;
}

int main(void)
{
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(trace);
    uint8_t bytes[128] = {0};
    unsigned serial = 0;
    for (unsigned pattern = 0; pattern < 16; ++pattern) {
        for (int i = 0; i < 5; ++i)
            bytes[i] = 7 + i + ((pattern >> (i % 4)) & 1) * 128;
        for (int size = 0; size <= 5; ++size) {
            descriptor(0, serial++, bytes, size, 1, -1, 0, 0, SIZE_MAX);
            descriptor(1, serial++, bytes, size, 1, -1, 0, 0, SIZE_MAX);
        }
    }
    for (int flags = 0; flags < 256; flags += 4) {
        uint8_t es[] = {0x56, 0x27, flags, 1, 2, 3, 4, 5, 6, 7};
        for (int keep = 0; keep < 2; ++keep)
            descriptor(2, serial++, es, sizeof(es), 1, flags & 4 ? 6 : -1, keep, 0, SIZE_MAX);
    }
    unsigned objects[] = {0, 1, 0x20, 0x40, 0x66, 0x67, 0x68, 0x69, 0x6b, 0xad, 0xe1, 0xff};
    unsigned aots[] = {1, 2, 5, 17, 29, 32, 33, 34, 36, 63};
    for (size_t i = 0; i < sizeof(objects) / sizeof(*objects); ++i)
        for (size_t a = 0; a < sizeof(aots) / sizeof(*aots); ++a) {
            int len = config(bytes, objects[i], 5, 9, aots[a], a % 12, 1 + a % 3);
            for (int f = 0; f < 3; ++f)
                descriptor(3, serial++, bytes, len, 3, f == 2 ? 16 : -1, 0,
                           f == 1 ? AV_CODEC_ID_AAC : AV_CODEC_ID_FLAC, f == 1 ? 16 : SIZE_MAX);
        }
    for (int flags = 0; flags < 8; ++flags) {
        memset(bytes, 0, sizeof(bytes));
        bytes[4] = flags & 1 ? 3 : 0x45;
        bytes[5] = 40;
        bytes[6] = 0x12; bytes[7] = 0x34;
        int cursor = 8;
        if (flags & 1) {
            bytes[cursor++] = (flags & 2 ? 0x40 : 0) | (flags & 4 ? 0x80 : 0);
            if (flags & 4) cursor += 2;
            if (flags & 2) { bytes[cursor++] = 3; cursor += 3; }
        }
        bytes[cursor++] = 4; bytes[cursor++] = 22;
        int n = cursor + config(bytes + cursor, 0x40, 5, 4, 2, 4, 2);
        for (int cut = 0; cut <= n + 1; ++cut)
            descriptor(4, serial++, bytes, cut, 2, cut % 2 ? -1 : cut, 0, AV_CODEC_ID_NONE, SIZE_MAX);
    }
    for (int n = 0; n <= 16; ++n) {
        int size = config(bytes, 0x40, n & 1 ? 5 : 6, n, 2, 4, 1);
        descriptor(3, serial++, bytes, size, 7, -1, 0, AV_CODEC_ID_AAC, SIZE_MAX);
    }
    return 0;
}
