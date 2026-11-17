/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavutil/common.h"
#include "libavutil/avassert.h"
#include "libavutil/error.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/log.h"

typedef struct Bytes {
    uint8_t *data;
    int capacity, length, pos, chunk, fail, reads, writes, seeks;
} Bytes;

static int read_bytes(void *opaque, uint8_t *dst, int n)
{
    Bytes *b = opaque;
    b->reads++;
    if (b->pos >= b->fail)
        return AVERROR(EIO);
    n = FFMIN(n, FFMIN(b->chunk, FFMIN(b->length, b->fail) - b->pos));
    if (!n)
        return AVERROR_EOF;
    memcpy(dst, b->data + b->pos, n);
    b->pos += n;
    return n;
}

static int write_bytes(void *opaque, const uint8_t *src, int n)
{
    Bytes *b = opaque;
    b->writes++;
    if (n > b->fail - b->pos)
        return AVERROR(ENOSPC);
    av_assert0(n <= b->capacity - b->pos);
    memcpy(b->data + b->pos, src, n);
    b->pos += n;
    b->length = FFMAX(b->length, b->pos);
    return n;
}

static int64_t seek_bytes(void *opaque, int64_t pos, int whence)
{
    Bytes *b = opaque;
    b->seeks++;
    if (whence == AVSEEK_SIZE)
        return b->length;
    if (whence != SEEK_SET || pos < 0 || pos > b->length)
        return AVERROR(EINVAL);
    b->pos = pos;
    return pos;
}

static AVIOContext *io_context(Bytes *b, int size, int direct, int writing, int seek)
{
    AVIOContext *io = avio_alloc_context(av_malloc(size), size, writing, b,
        writing ? NULL : read_bytes, writing ? write_bytes : NULL, seek ? seek_bytes : NULL);
    av_assert0(io);
    io->direct = direct;
    return io;
}

static void free_io(AVIOContext **io)
{
    av_freep(&(*io)->buffer);
    avio_context_free(io);
}

static void read_case(const uint8_t *data, int length, int buffer, int direct, int fail)
{
    Bytes b = { .data = (uint8_t *)data, .length = length, .chunk = 3, .fail = fail };
    AVIOContext *io = io_context(&b, buffer, direct, 0, 0);
    AVFormatContext *fmt = avformat_alloc_context();
    AVPacket *pkt = av_packet_alloc(), *held = av_packet_alloc();
    av_assert0(fmt && pkt && held);
    fmt->pb = io;
    fmt->flags |= AVFMT_FLAG_CUSTOM_IO | AVFMT_FLAG_NOPARSE | AVFMT_FLAG_NOFILLIN;
    int ret = avformat_open_input(&fmt, NULL, av_find_input_format("ivf"), NULL), count = 0;
    printf("read %d %d %d open %d", buffer, direct, fail, ret);
    if (ret == 0) {
        const AVStream *st = fmt->streams[0];
        printf(" stream %d %d %d/%d", st->codecpar->width, st->codecpar->height,
               st->time_base.num, st->time_base.den);
        while ((ret = av_read_frame(fmt, pkt)) >= 0) {
            av_assert0(++count <= 3);
            printf(" packet %"PRId64"/%"PRId64"/%d/%d", pkt->pos, pkt->pts, pkt->size, pkt->flags);
            if (count == 1)
                av_packet_move_ref(held, pkt);
            else
                av_packet_unref(pkt);
        }
        avformat_close_input(&fmt);
        if (held->size) {
            av_assert0(held->pos >= 0 && held->pos + 12 + held->size <= length);
            av_assert0(!memcmp(data + held->pos + 12, held->data, held->size));
        }
    }
    printf(" terminal %d/%d/%d/%d\n", ret, io->error, b.pos, b.reads);
    av_packet_free(&held);
    av_packet_free(&pkt);
    free_io(&io);
}

static void write_case(int buffer, int direct, int seek, int fail)
{
    uint8_t out[256] = {0};
    Bytes b = { .data = out, .capacity = sizeof(out), .fail = fail };
    AVIOContext *io = io_context(&b, buffer, direct, 1, seek);
    AVFormatContext *fmt = NULL;
    av_assert0(avformat_alloc_output_context2(&fmt, NULL, "ivf", NULL) == 0);
    AVStream *st = avformat_new_stream(fmt, NULL);
    AVPacket *pkt = av_packet_alloc();
    av_assert0(st && pkt);
    st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
    st->codecpar->codec_id = AV_CODEC_ID_VP8;
    st->codecpar->width = 17;
    st->codecpar->height = 15;
    st->time_base = (AVRational){ 3, 1000 };
    fmt->pb = io;
    fmt->flags |= AVFMT_FLAG_CUSTOM_IO;
    int ret = avformat_write_header(fmt, NULL);
    printf("write %d %d %d %d header %d", buffer, direct, seek, fail, ret);
    if (ret >= 0) {
        for (int i = 0; i < 2; i++) {
            av_assert0(av_new_packet(pkt, 13 + i) == 0);
            memset(pkt->data, 79 + i, pkt->size);
            pkt->pts = pkt->dts = ((int64_t)1 << 39) + i * 7;
            pkt->duration = 7;
            ret = av_write_frame(fmt, pkt);
            printf(" packet %d", ret);
            av_assert0(pkt->size == 13 + i && pkt->data[0] == 79 + i);
            av_packet_unref(pkt);
        }
        ret = av_write_trailer(fmt);
    }
    avio_flush(io);
    printf(" terminal %d/%d/%d/%d/%d bytes ", ret, io->error, b.pos, b.writes, b.seeks);
    for (int i = 0; i < b.length; i++)
        printf("%02x", b.data[i]);
    putchar('\n');
    av_packet_free(&pkt);
    avformat_free_context(fmt);
    free_io(&io);
}

static void short_probes(void)
{
    static const uint8_t signature[] = { 'D', 'K', 'I', 'F', 0, 0, 32, 0 };
    uint8_t padded[sizeof(signature) + AVPROBE_PADDING_SIZE] = { 0 };
    const AVInputFormat *ivf = av_find_input_format("ivf");
    for (int n = 0; n <= (int)sizeof(signature); ++n) {
        int score = 0;
        memcpy(padded, signature, n);
        AVProbeData p = { .filename = "", .buf = padded, .buf_size = n };
        const AVInputFormat *format = av_probe_input_format3(&p, 1, &score);
        printf("probe %d %d %d\n", n, format == ivf, score);
        if (n >= 7)
            av_assert0(format == ivf && score == AVPROBE_SCORE_MAX - 2);
    }
}

int main(void)
{
    short_probes();
    uint8_t data[76] = {0};
    memcpy(data, "DKIF\0\0\x20\0VP80", 12);
    AV_WL16(data + 12, 17); AV_WL16(data + 14, 15);
    AV_WL32(data + 16, 1000); AV_WL32(data + 20, 3); AV_WL32(data + 24, 2);
    AV_WL32(data + 32, 10); AV_WL64(data + 36, ((uint64_t)1 << 39) + 1);
    AV_WL32(data + 54, 10); AV_WL64(data + 58, ((uint64_t)1 << 39) + 7);
    for (int i = 0; i < 10; i++) data[44 + i] = i + 17, data[66 + i] = i + 79;
    av_log_set_level(AV_LOG_QUIET);
    int sizes[] = {1, 7, 32}, fails[] = {3, 12, 24, 35, 45, 72, 256};
    for (size_t s = 0; s < 3; s++) for (int d = 0; d < 2; d++)
        for (size_t f = 0; f < 7; f++) {
            read_case(data, sizeof(data), sizes[s], d, fails[f]);
            for (int seek = 0; seek < 2; seek++)
                write_case(sizes[s], d, seek, fails[f]);
        }
    return 0;
}
