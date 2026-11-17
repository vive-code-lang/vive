/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/isom.h"
#include "libavformat/mov_chan.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

typedef struct Input {
    const uint8_t *data;
    int pos, length, chunk;
} Input;

static int read_bytes(void *opaque, uint8_t *dst, int length)
{
    Input *in = opaque;
    length = FFMIN(length, FFMIN(in->chunk, in->length - in->pos));
    if (length <= 0) return AVERROR_EOF;
    memcpy(dst, in->data + in->pos, length);
    in->pos += length;
    return length;
}

static int64_t seek_bytes(void *opaque, int64_t offset, int whence)
{
    Input *in = opaque;
    if (whence == AVSEEK_SIZE) return in->length;
    int64_t pos = offset + (whence == SEEK_CUR ? in->pos : whence == SEEK_END ? in->length : 0);
    if (pos < 0 || pos > in->length) return AVERROR(EINVAL);
    return in->pos = pos;
}

static int trace;
static void log_message(void *ctx, int level, const char *fmt, va_list args)
{
    if (trace) {
        printf("log %d ", level);
        vprintf(fmt, args);
    }
}

static void choices(AVCodecParameters *par)
{
    const enum AVCodecID codecs[] = { AV_CODEC_ID_AAC, AV_CODEC_ID_AC3, AV_CODEC_ID_ALAC, AV_CODEC_ID_PCM_S16BE };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(codecs); i++) {
        uint32_t tag, mask, *desc = NULL;
        par->codec_id = codecs[i];
        int r = ff_mov_get_channel_layout_tag(par, &tag, &mask, &desc);
        printf(" choice %d/%u/%u", r, tag, mask);
        if (desc) {
            for (int j = 0; j < par->ch_layout.nb_channels; j++) printf("/%u", desc[j]);
            av_free(desc);
        }
    }
}

static void reader(uint32_t tag, uint32_t bitmap, uint32_t num, const uint32_t *labels,
                   int encoded, int avail, int64_t size, int old, int strict, size_t alloc)
{
    uint8_t wire[512] = {0};
    AV_WB32(wire, tag);
    AV_WB32(wire + 4, bitmap);
    AV_WB32(wire + 8, num);
    for (int i = 0; i < encoded; i++) {
        AV_WB32(wire + 12 + i * 20, labels[i]);
        for (int j = 0; j < 16; j++) wire[16 + i * 20 + j] = 19 * i + j;
    }
    Input in = { wire, 0, avail, 1 + (tag + bitmap + num) % 13 };
    AVFormatContext *s = avformat_alloc_context();
    AVStream *st = avformat_new_stream(s, NULL);
    AVIOContext *io = avio_alloc_context(av_malloc(17), 17, 0, &in, read_bytes, NULL, old & 1 ? seek_bytes : NULL);
    AVChannelLayout *ch = &st->codecpar->ch_layout;
    if (old > 0) av_channel_layout_default(ch, old);
    s->strict_std_compliance = strict;
    printf("read %08x %08x %u %d %"PRId64" %d %d %zu\n", tag, bitmap, num, avail, size, old, strict, alloc);
    av_max_alloc(alloc);
    trace = 1;
    int r = ff_mov_read_chan(s, io, st, size);
    trace = 0;
    av_max_alloc(SIZE_MAX);
    printf("state %d %"PRId64" %d %d %d %d %d", r, avio_tell(io), in.pos, io->eof_reached, io->error,
           ch->order, ch->nb_channels);
    if (ch->order == AV_CHANNEL_ORDER_NATIVE) printf(" mask=%"PRIx64, ch->u.mask);
    for (int i = 0; i < ch->nb_channels; i++)
        printf(" %d", av_channel_layout_channel_from_index(ch, i));
    if (ch->order != AV_CHANNEL_ORDER_UNSPEC) choices(st->codecpar);
    puts("");
    av_freep(&io->buffer);
    avio_context_free(&io);
    avformat_free_context(s);
}

static void writer(uint64_t mask)
{
    AVIOContext *pb = NULL;
    uint8_t *bytes = NULL;
    avio_open_dyn_buf(&pb);
    ff_mov_write_chan(pb, mask);
    int n = avio_close_dyn_buf(pb, &bytes);
    printf("write %"PRIx64" ", mask);
    for (int i = 0; i < n; i++) printf("%02x", bytes[i]);
    puts("");
    av_free(bytes);
}

int main(void)
{
    av_log_set_callback(log_message);
    const uint32_t labels[] = { 2, 1, 0, 18, 19, 34, 35, 36, 37, 38, 39, 40, UINT32_MAX };
    int n = FF_ARRAY_ELEMS(labels), bytes = 12 + n * 20, tail = bytes + 7;
    for (int code = 100; code <= 195; code++)
        for (int count = 1; count <= 24; count++)
            reader((code << 16) | count, 0, 0, NULL, 0, 23, 23, 0, 0, SIZE_MAX);
    for (int existing = 0; existing <= 5; existing++) {
        const uint32_t masks[] = {0, 1, 3, 0x3f, 0x3ffff, 0x40000, UINT32_MAX};
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(masks); j++)
            reader(0x10000, masks[j], 0, NULL, 0, 27, 27, existing, 0, SIZE_MAX);
        reader(101U<<16|2, 0, 0, NULL, 0, 27, 27, existing, 1, 0);
        reader(101U<<16|2, 0, 0, NULL, 0, 27, 27, existing, 1, SIZE_MAX);
        reader(147U<<16, 0, 0, NULL, 0, 27, 27, existing, 0, SIZE_MAX);
    }
    for (int old = 0; old <= n + 1; old++) {
        for (int strict = -1; strict <= 2; strict++) {
            reader(0, 0, n, labels, n, tail, tail, old, strict, SIZE_MAX);
            reader(0, 0, n, labels, n, tail, tail, old, strict, 0);
        }
    }
    for (int cut = 0; cut <= bytes; cut++)
        reader(0, 0, n, labels, n, cut, tail, n, 1, SIZE_MAX);
    for (int64_t size = -1; size <= 13; size++)
        reader(0, 0, UINT32_MAX, NULL, 0, 36, size, 2, 0, SIZE_MAX);
    reader(0, 0, UINT32_MAX, NULL, 0, 36, INT64_MAX, 2, 0, SIZE_MAX);
    reader(0, 0, 0, NULL, 0, 36, 12, 2, 0, SIZE_MAX);
    void *iterator = NULL;
    const AVChannelLayout *standard;
    while ((standard = av_channel_layout_standard(&iterator)))
        if (standard->order == AV_CHANNEL_ORDER_NATIVE)
            writer(standard->u.mask);
    for (int bit = 0; bit < 64; bit++) writer((UINT64_C(1) << bit) | 3);
    writer(0);
    writer(AV_CH_LAYOUT_5POINT1_BACK | AV_CH_LAYOUT_STEREO_DOWNMIX);
    writer(AV_CH_LAYOUT_2_1 | AV_CH_LOW_FREQUENCY);
    writer(AV_CH_LAYOUT_QUAD | AV_CH_LOW_FREQUENCY);
    writer(AV_CH_LAYOUT_2_2 | AV_CH_LOW_FREQUENCY);
    return 0;
}
