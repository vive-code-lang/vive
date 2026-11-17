/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavformat/riff.h"
#include "libavutil/mem.h"
#include "libavutil/pixfmt.h"

typedef struct {
    uint8_t bytes[4096], alternate[32];
    int size, pos, quantum, failure, calls, switching, switched, trace;
    AVStream *st;
    AVCodecParameters *par, *other;
    uint32_t *published;
} IO;

static void dump(const uint8_t *p, int n)
{
    for (int i = 0; i < n; i++) printf("%02x", p[i]);
}

static int read_packet(void *opaque, uint8_t *buf, int n)
{
    IO *io = opaque;
    int used = FFMIN(n, FFMIN(io->size - io->pos, io->quantum));
    io->calls++;
    if (io->trace)
        printf(" r%d/%d/%d/%"PRIu32"/%d/%d/%d", io->pos, n, used, *io->published,
               io->st->codecpar->width, io->st->codecpar->height, io->st->codecpar->bits_per_coded_sample);
    if (io->switching && !io->switched && io->pos >= 6) {
        io->st->codecpar = io->other;
        io->switched = 1;
    }
    if (!used) return io->failure ? AVERROR(EIO) : AVERROR_EOF;
    memcpy(buf, io->bytes + io->pos, used);
    io->pos += used;
    return used;
}

static int write_packet(void *opaque, const uint8_t *buf, int n)
{
    IO *io = opaque;
    io->calls++;
    if (io->trace) printf(" w%d/%d", io->pos, n);
    if (io->calls == io->failure) return AVERROR(EIO);
    if (n < 0 || n > (int)sizeof(io->bytes) - io->pos) abort();
    memcpy(io->bytes + io->pos, buf, n);
    io->pos += n;
    if (!io->switched && io->par) {
        AVCodecParameters *p = io->par;
        if (io->switching == 1 && io->pos >= 4) {
            p->width = 23; p->height = -13; p->codec_tag = 0x13572468;
            p->bits_per_coded_sample = 4; p->codec_id = AV_CODEC_ID_MSRLE;
        } else if (io->switching == 2 && io->pos >= 44) {
            p->bits_per_coded_sample = 3;
        } else if ((io->switching == 3 || io->switching == 4) && io->pos >= 16) {
            p->extradata = io->alternate;
            p->extradata_size = io->switching == 4 ? 1 : (int)sizeof(io->alternate);
        } else {
            return n;
        }
        io->switched = 1;
    }
    return n;
}

static AVIOContext *open_io(IO *io, int capacity, int write)
{
    AVIOContext *pb = avio_alloc_context(av_malloc(capacity), capacity, write, io,
                                         write ? NULL : read_packet, write ? write_packet : NULL, NULL);
    if (!pb) abort();
    return pb;
}

static void close_io(AVIOContext *pb)
{
    av_freep(&pb->buffer);
    avio_context_free(&pb);
}

static void bitmap_read(int n, int step, int size_mode, int failure, int switching)
{
    AVCodecParameters par = { .width = 101, .height = 102, .bits_per_coded_sample = 103 };
    AVCodecParameters other = { .width = 201, .height = 202, .bits_per_coded_sample = 203 };
    AVStream st = { .codecpar = &par };
    uint32_t size = 0x12345678;
    IO io = { .size = n, .quantum = step, .failure = failure, .switching = switching,
              .trace = switching || n == 23, .st = &st, .other = &other, .published = &size };
    for (unsigned i = 0; i < 45; i++) io.bytes[i] = 0x92 + 17 * i;
    AVIOContext *pb = open_io(&io, 7, 0);
    printf("read %d/%d/%d/%d/%d", n, step, size_mode, failure, switching);
    int tag = ff_get_bmp_header(pb, &st, size_mode == 0 ? NULL : size_mode == 1 ? &size : (uint32_t *)&par.height);
    printf(" -> %08x/%08"PRIx32" %d/%d/%d %d/%d/%d at %"PRId64" e%d eof%d calls%d/%d\n", tag, size,
           par.width, par.height, par.bits_per_coded_sample, other.width, other.height, other.bits_per_coded_sample,
           avio_tell(pb), pb->error, pb->eof_reached, io.calls, io.switched);
    close_io(pb);
}

static void bitmap_write(int profile, int extra_kind, int flags, int switch_at, int failure)
{
    static const struct {
        enum AVPixelFormat format;
        enum AVCodecID codec;
        int bits, width, height;
        unsigned tag;
    } cases[] = {
        { AV_PIX_FMT_BGR24, AV_CODEC_ID_RAWVIDEO, 0, 17, 9, 0 },
        { AV_PIX_FMT_BGR24, AV_CODEC_ID_RAWVIDEO, 24, 17, -9, 0 },
        { AV_PIX_FMT_NONE, AV_CODEC_ID_RAWVIDEO, 1, 17, 9, 0 },
        { AV_PIX_FMT_MONOWHITE, AV_CODEC_ID_RAWVIDEO, 1, 17, 9, 0 },
        { AV_PIX_FMT_MONOBLACK, AV_CODEC_ID_RAWVIDEO, 1, 17, 9, 0 },
        { AV_PIX_FMT_PAL8, AV_CODEC_ID_RAWVIDEO, 4, 17, 9, 0 },
        { AV_PIX_FMT_PAL8, AV_CODEC_ID_MSRLE, 8, 17, 9, 0x454c524d },
        { AV_PIX_FMT_YUV420P, AV_CODEC_ID_MPEG4, 12, 21, 19, 0x58564944 },
    };
    uint8_t extra[32] = {13, 17, 19, 23};
    AVCodecParameters p = { .format = cases[profile].format, .codec_id = cases[profile].codec,
        .bits_per_coded_sample = cases[profile].bits, .width = cases[profile].width,
        .height = cases[profile].height, .codec_tag = cases[profile].tag };
    if (extra_kind) {
        p.extradata = extra;
        p.extradata_size = extra_kind < 3 ? extra_kind + 2 : extra_kind == 3 ? 9 : 12;
        if (extra_kind >= 3) {
            memcpy(extra + p.extradata_size - 9, "BottomUp", 9);
            if (extra_kind == 5) extra[p.extradata_size - 1] = '!';
        }
    }
    IO io = { .switching = switch_at, .trace = !!switch_at || !!failure, .failure = failure, .par = &p };
    memset(io.alternate, 0x81, sizeof(io.alternate));
    AVIOContext *pb = open_io(&io, switch_at || failure ? 4 : 29, 1);
    printf("write %d/%d/%d/%d/%d", profile, extra_kind, flags, switch_at, failure);
    ff_put_bmp_header(pb, &p, flags & 1, flags & 2, flags & 4);
    avio_flush(pb);
    if (switch_at == 4 && (!io.switched || pb->error != AVERROR_INVALIDDATA || io.pos > 40))
        exit(2);
    printf(" -> %d/%d/%d:%d ", io.calls, io.switched, pb->error, io.pos);
    dump(io.bytes, io.pos);
    putchar('\n');
    close_io(pb);
}

static void guids(void)
{
    for (int n = 0; n <= 17; n++) for (int e = 0; e < 2; e++) {
        IO src = { .size = n, .quantum = 3, .failure = e };
        ff_asf_guid guid;
        for (int i = 0; i < 17; i++) src.bytes[i] = 177 - 5 * i;
        memset(guid, 0xcd, sizeof(guid));
        AVIOContext *pb = open_io(&src, 5, 0);
        int ret = ff_get_guid(pb, &guid);
        printf("guid-read %d/%d -> %d/%d/%d/%"PRId64" ", n, e, ret, pb->error, src.calls, avio_tell(pb));
        dump(guid, 16); putchar('\n'); close_io(pb);
    }
    ff_asf_guid base; for (int i = 0; i < 16; i++) base[i] = 7 * i + 11;
    for (int e = 0; e < 4; e++) {
        IO io = { .failure = e, .trace = 1 };
        AVIOContext *pb = open_io(&io, 5, 1);
        printf("guid-write %d", e);
        ff_put_guid(pb, &base); avio_flush(pb);
        printf(" -> %d/%d ", pb->error, io.pos); dump(io.bytes, io.pos); putchar('\n'); close_io(pb);
    }
    AVCodecGuid rows[] = {{.id=AV_CODEC_ID_FLAC}, {.id=AV_CODEC_ID_PNG}, {.id=AV_CODEC_ID_FLAC},
                          {.id=AV_CODEC_ID_NONE}, {.id=AV_CODEC_ID_AAC}, {.id=AV_CODEC_ID_NONE}};
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(rows); i++) {
        memcpy(rows[i].guid, base, 16);
        if (i > 1) rows[i].guid[15] ^= i;
    }
    for (unsigned start = 0; start <= 3; start++) {
        printf("lookup %u", start);
        if (rows[start].id == AV_CODEC_ID_NONE)
            printf(" empty %d", ff_codec_guid_get_id(rows + start, NULL));
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(rows); i++) {
            const ff_asf_guid *found = ff_get_codec_guid(rows[i].id, rows + start);
            int row = -1;
            for (unsigned j = 0; j < FF_ARRAY_ELEMS(rows); j++) if (found == &rows[j].guid) row = j;
            printf(" %d:%d", row, ff_codec_guid_get_id(rows + start, rows[i].guid));
        }
        for (int j = 0; j < 16; j++) {
            ff_asf_guid key; memcpy(key, base, 16); key[j] ^= 0x80;
            printf(" %d", ff_codec_guid_get_id(rows + start, key));
        }
        putchar('\n');
    }
}

static void params(void)
{
    static const struct {
        enum AVMediaType kind;
        enum AVCodecID codec;
        int sample_rate, align, frame_size;
        int64_t bitrate;
        AVRational base;
    } cases[] = {
        {AVMEDIA_TYPE_AUDIO, AV_CODEC_ID_MP3, 44100, 4, 13, 128000, {1,90000}},
        {AVMEDIA_TYPE_AUDIO, AV_CODEC_ID_PCM_S16LE, 8000, 2, 73, 128000, {1,8000}},
        {AVMEDIA_TYPE_VIDEO, AV_CODEC_ID_RAWVIDEO, 0, 3, 0, 0, {3003,90000}},
        {AVMEDIA_TYPE_DATA, AV_CODEC_ID_NONE, 0, 17, 0, 0, {-30,120}},
        {AVMEDIA_TYPE_SUBTITLE, AV_CODEC_ID_NONE, 0, 8, 0, 0, {1001,25000}},
        {AVMEDIA_TYPE_AUDIO, AV_CODEC_ID_NONE, 12345, 0, 0, 0, {1,12345}},
        {AVMEDIA_TYPE_AUDIO, AV_CODEC_ID_NONE, 0, 7, 0, -119, {1,1}},
        {AVMEDIA_TYPE_AUDIO, AV_CODEC_ID_NONE, 0, 3, 0, INT64_C(0x100000126), {1,1}},
    };
    static const int aliases[][3] = {{0,1,2},{0,0,2},{0,1,0},{0,1,1},{0,0,0}};
    for (unsigned c = 0; c < FF_ARRAY_ELEMS(cases); c++)
        for (unsigned a = 0; a < FF_ARRAY_ELEMS(aliases) + 2; a++) {
            AVCodecParameters p = { .codec_type=cases[c].kind,.codec_id=cases[c].codec,.sample_rate=cases[c].sample_rate,
                .block_align=cases[c].align,.frame_size=cases[c].frame_size,.bit_rate=cases[c].bitrate };
            AVStream st = {.codecpar=&p,.time_base=cases[c].base};
            int slots[] = {17,19,23}, *rate, *size, *scale;
            if (a < FF_ARRAY_ELEMS(aliases)) {
                rate = slots + aliases[a][0]; size = slots + aliases[a][1]; scale = slots + aliases[a][2];
            } else if (a == FF_ARRAY_ELEMS(aliases)) {
                rate = &st.time_base.den; size = slots; scale = &st.time_base.num;
            } else {
                rate = slots; size = &p.sample_rate; scale = &p.block_align;
            }
            ff_parse_specific_params(&st, rate, size, scale);
            printf("params %u/%u -> %d/%d/%d slots %d/%d/%d base %d/%d fields %d/%d\n", c, a,
                   *rate,*size,*scale,slots[0],slots[1],slots[2],st.time_base.num,st.time_base.den,p.sample_rate,p.block_align);
        }
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "shorter-rebind")) {
        bitmap_write(0, 5, 0, 4, 0);
        return 0;
    }
    for (int n = 0; n <= 41; n++)
        for (int size = 0; size < 3; size++)
            bitmap_read(n, n % 7 + 1, size, n & 1, 0);
    bitmap_read(40, 2, 1, 0, 1);
    for (int pi = 0; pi < 8; pi++) for (int ex = 0; ex < 6; ex++)
        for (int fl = 0; fl < 8; fl++) bitmap_write(pi, ex, fl, 0, 0);
    bitmap_write(0, 1, 0, 1, 0);
    bitmap_write(2, 0, 0, 2, 0);
    bitmap_write(5, 4, 0, 3, 0);
    bitmap_write(7, 1, 0, 0, 3);
    guids(); params();
    return 0;
}
