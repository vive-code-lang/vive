/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* A client of the registered FFInputFormat. Dump the partially populated stream
 * and AVIO state even when the public open wrapper would discard them. */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/packet.h"
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/error.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

extern const FFInputFormat ff_caf_demuxer;

typedef struct Input {
    uint8_t *wire;
    unsigned size, pos, chunk, reject, fail_read, arm, cap, reads, seeks;
} Input;

static void limit_alloc(Input *in)
{
    if (in->pos >= in->arm)
        av_max_alloc(in->cap);
}

static int pull(void *opaque, uint8_t *dst, int size)
{
    Input *in = opaque;
    in->reads++;
    if (in->pos >= in->fail_read)
        return AVERROR(EIO);
    if (in->pos >= in->size)
        return AVERROR_EOF;
    unsigned count = FFMIN((unsigned)size, FFMIN(in->chunk, in->size - in->pos));
    count = FFMIN(count, in->fail_read - in->pos);
    memcpy(dst, in->wire + in->pos, count);
    in->pos += count;
    limit_alloc(in);
    return count;
}

static int64_t seek(void *opaque, int64_t pos, int whence)
{
    Input *in = opaque;
    in->seeks++;
    if (whence == AVSEEK_SIZE)
        return in->size;
    if (in->reject || pos < 0 || pos > in->size || whence != SEEK_SET)
        return AVERROR(EIO);
    in->pos = pos;
    return pos;
}

static void hex(const uint8_t *p, size_t n)
{
    for (size_t i = 0; i < n; i++)
        printf("%02x", p[i]);
}

static void diagnostic(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        printf("log %d ", level);
        vprintf(format, args);
    }
}

static void run(unsigned serial, Input *in, unsigned seekable)
{
    printf("case %u\n", serial);
    AVProbeData probe = { .buf = in->wire, .buf_size = in->size };
    printf("probe %d\n", ff_caf_demuxer.read_probe(&probe));
    AVFormatContext *s = avformat_alloc_context();
    s->iformat = &ff_caf_demuxer.p;
    s->priv_data = av_mallocz(ff_caf_demuxer.priv_data_size);
    s->pb = avio_alloc_context(av_malloc(37), 37, 0, in, pull, NULL, seekable ? seek : NULL);
    limit_alloc(in);
    int rc = ff_caf_demuxer.read_header(s);
    av_max_alloc(SIZE_MAX);
    /* Prevent subsequent data inspection from imposing a new allocation fault. */
    in->arm = UINT32_MAX;
    printf("header %d %"PRId64" %d %d %u %u %u\n", rc, avio_tell(s->pb), s->pb->error,
           s->pb->eof_reached, s->nb_streams, in->reads, in->seeks);
    for (unsigned i = 0; i < s->nb_streams; ++i) {
        AVStream *st = s->streams[i];
        AVCodecParameters *p = st->codecpar;
        printf("stream %d %d %u %d %d %d %d %d %d %"PRId64" %d %"PRId64" %"PRId64" %"PRId64
               " %d %d %d\n", p->codec_type, p->codec_id, p->codec_tag, p->sample_rate,
               p->ch_layout.order, p->ch_layout.nb_channels, p->bits_per_coded_sample, p->block_align,
               p->frame_size, p->bit_rate, p->initial_padding, st->nb_frames, st->duration, st->start_time,
               st->time_base.num, st->time_base.den, ffstream(st)->need_parsing);
        if (p->ch_layout.order == AV_CHANNEL_ORDER_NATIVE)
            printf("mask %"PRIx64"\n", p->ch_layout.u.mask);
        if (p->ch_layout.order == AV_CHANNEL_ORDER_CUSTOM && p->ch_layout.u.map) {
            for (int ch = 0; ch < p->ch_layout.nb_channels; ch++)
                printf("channel %d %d\n", ch, p->ch_layout.u.map[ch].id);
        }
        printf("extra %d %d ", p->extradata_size, !!p->extradata);
        if (p->extradata && p->extradata_size > 0)
            hex(p->extradata, p->extradata_size);
        putchar('\n');
    }
    const AVDictionaryEntry *e = NULL;
    while ((e = av_dict_iterate(s->metadata, e))) {
        printf("tag ");
        hex((const uint8_t *)e->key, strlen(e->key));
        putchar(' ');
        hex((const uint8_t *)e->value, strlen(e->value));
        putchar('\n');
    }
    if (!rc) {
        AVPacket *pkt = av_packet_alloc();
        int moved = ff_caf_demuxer.read_packet(s, pkt);
        printf("packet %d %d %"PRId64" %"PRId64" %"PRId64" %d ", moved, pkt->size,
               pkt->pos, pkt->pts, pkt->duration, pkt->flags);
        if (pkt->data && pkt->size > 0)
            hex(pkt->data, pkt->size);
        putchar('\n');
        av_packet_free(&pkt);
    }
    av_freep(&s->pb->buffer);
    avio_context_free(&s->pb);
    avformat_free_context(s);
}

int main(void)
{
    uint8_t header[24];
    av_log_set_callback(diagnostic);
    for (unsigned i = 0; fread(header, 1, sizeof(header), stdin) == sizeof(header); ++i) {
        Input in = { .size = AV_RB32(header), .chunk = AV_RB32(header + 4),
                     .reject = AV_RB32(header + 8) >> 1, .fail_read = AV_RB32(header + 12),
                     .arm = AV_RB32(header + 16), .cap = AV_RB32(header + 20) };
        in.wire = av_mallocz((size_t)in.size + AVPROBE_PADDING_SIZE);
        if (!in.wire || fread(in.wire, 1, in.size, stdin) != in.size)
            return 2;
        run(i, &in, AV_RB32(header + 8) & 1);
        av_free(in.wire);
    }
    return ferror(stdin) != 0;
}
