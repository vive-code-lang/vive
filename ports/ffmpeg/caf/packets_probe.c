/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include CAF_DEMUX_UNIT

/* Exercise the original private pakt callback as well as the registered reader
 * and seeker. State left behind on partial input is part of the comparison. */
typedef struct CafProbeIO {
    const uint8_t *bytes;
    int size, pos, chunk, forbid_seek, fault_after_read;
} CafProbeIO;

static int read_input(void *opaque, uint8_t *out, int size)
{
    CafProbeIO *in = opaque;
    size = FFMIN(FFMIN(size, in->chunk), in->size - in->pos);
    if (!size)
        return AVERROR_EOF;
    memcpy(out, in->bytes + in->pos, size);
    in->pos += size;
    if (in->fault_after_read)
        av_max_alloc(1);
    return size;
}

static int64_t seek_input(void *opaque, int64_t off, int whence)
{
    CafProbeIO *in = opaque;
    if (whence == AVSEEK_SIZE)
        return in->size;
    if (in->forbid_seek || whence != SEEK_SET || off < 0 || off > in->size)
        return AVERROR(EIO);
    return in->pos = off;
}

static AVFormatContext *context(CafProbeIO *in, int align, int frames)
{
    AVFormatContext *s = avformat_alloc_context();
    AVStream *st = avformat_new_stream(s, NULL);
    CafContext *caf = s->priv_data = av_mallocz(sizeof(*caf));
    caf->bytes_per_packet = align;
    caf->frames_per_packet = frames;
    caf->num_bytes = 87;
    caf->num_packets = 61;
    caf->frame_cnt = -2;
    st->duration = 11;
    st->codecpar->initial_padding = 2;
    st->codecpar->codec_id = AV_CODEC_ID_OPUS;
    st->codecpar->extradata = av_mallocz(19 + AV_INPUT_BUFFER_PADDING_SIZE);
    st->codecpar->extradata_size = 19;
    s->pb = avio_alloc_context(av_malloc(13), 13, 0, in, read_input, NULL, seek_input);
    return s;
}

static void close_context(AVFormatContext *s)
{
    av_freep(&s->pb->buffer);
    avio_context_free(&s->pb);
    avformat_free_context(s);
}

static void state(AVFormatContext *s, int result)
{
    AVStream *st = s->streams[0];
    CafContext *caf = s->priv_data;
    printf("%d @%"PRId64" eof=%d err=%d p=%"PRId64" f=%"PRId64" n=%"PRId64" b=%"PRId64
           " frames=%"PRId64" d=%"PRId64" trim=%d,%u cookie=%u\n",
           result, avio_tell(s->pb), s->pb->eof_reached, s->pb->error, caf->packet_cnt, caf->frame_cnt,
           caf->num_packets, caf->num_bytes, st->nb_frames, st->duration, st->codecpar->initial_padding,
           caf->remainder, AV_RL16(st->codecpar->extradata + 10));
    for (int i = 0; i < avformat_index_get_entries_count(st); ++i) {
        const AVIndexEntry *e = avformat_index_get_entry(st, i);
        printf("  %d %"PRId64" %"PRId64" %d %d %d\n", i, e->pos, e->timestamp,
               e->size, e->min_distance, e->flags);
    }
}

static int descriptor(uint8_t *dst, unsigned n)
{
    uint8_t reversed[4];
    int count = 0;
    do {
        reversed[count++] = n & 0x7f;
        n >>= 7;
    } while (n);
    for (int i = 0; i < count; ++i)
        dst[i] = reversed[count - 1 - i] | (i + 1 < count ? 0x80 : 0);
    return count;
}

static int table(uint8_t *out, int align, int step, uint64_t n, unsigned front, unsigned back)
{
    static const unsigned widths[] = {1, 132, 0, 5};
    static const unsigned ticks[] = {7, 0, 16386, 3};
    int at = 24;
    AV_WB64(out, n);
    AV_WB64(out + 8, 0x7fffffff);
    AV_WB32(out + 16, front);
    AV_WB32(out + 20, back);
    for (int i = 0; i < 4; ++i) {
        if (!align)
            at += descriptor(out + at, widths[i]);
        if (!step)
            at += descriptor(out + at, ticks[i]);
    }
    return at;
}

static void tables(int mode, int cut, int declared, int fault, int seed, uint64_t n, unsigned front)
{
    uint8_t buf[128] = {0};
    int align = mode & 1 ? 3 : 0, step = mode & 2 ? 5 : 0;
    int bytes = table(buf, align, step, n, front, mode == 4 ? 20000 : 1);
    if (mode == 8) {
        const uint8_t groups[] = {0xff, 0xff, 0xff, 0xff, 0x81, 1, 3, 0x80, 0, 8, 6, 4, 7};
        memcpy(buf + 24, groups, sizeof(groups));
        bytes = 24 + sizeof(groups);
    }
    int second = table(buf + bytes, align, step, 4, 3, 2);
    CafProbeIO in = {buf, cut >= 0 ? cut : bytes + second, 0, seed ? 1 : 7};
    AVFormatContext *s = context(&in, align, step);
    CafContext *caf = s->priv_data;
    caf->data_size = mode == 7 ? -1 : 18;
    if (seed) {
        av_add_index_entry(s->streams[0], 91, -4, 9, 7, AVINDEX_KEYFRAME);
        av_add_index_entry(s->streams[0], 1, 5, 2, 7, AVINDEX_DISCARD_FRAME);
        av_add_index_entry(s->streams[0], 47, 14, 4, 6, AVINDEX_KEYFRAME);
    }
    printf("T %d %d %d %d %d %"PRIu64" %u\n", mode, cut, declared, fault, seed, n, front);
    if (fault)
        av_max_alloc(1);
    int rc = read_pakt_chunk(s, declared == 99 ? bytes : declared);
    av_max_alloc(SIZE_MAX);
    state(s, rc);
    if (cut < 0 && !rc) {
        rc = read_pakt_chunk(s, second);
        state(s, rc);
    }
    close_context(s);
}

static void dump_packet(const AVPacket *pkt)
{
    printf("  packet %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d %d\n",
           pkt->size, pkt->stream_index, pkt->pts, pkt->dts, pkt->duration, pkt->pos, pkt->flags,
           pkt->side_data_elems);
    for (int i = 0; i < pkt->side_data_elems; ++i) {
        printf("  side %d %zu ", pkt->side_data[i].type, pkt->side_data[i].size);
        fwrite(pkt->side_data[i].data, 1, pkt->side_data[i].size, stdout);
    }
    if (pkt->size > 0)
        fwrite(pkt->data, 1, pkt->size, stdout);
    putchar('\n');
}

static void packets(int mode, int data_size, int fault)
{
    uint8_t buf[89];
    for (int i = 0; i < sizeof(buf); ++i) buf[i] = i + 17;
    CafProbeIO in = {buf, sizeof(buf), 0, 5};
    AVFormatContext *s = context(&in, mode == 0 ? 3 : mode == 1 ? 4111 : (mode == 2 || mode >= 5) ? 0 : 5,
                                mode <= 1 ? 1 : (mode == 2 || mode >= 5) ? 0 : 7);
    CafContext *caf = s->priv_data;
    AVStream *st = s->streams[0];
    AVPacket *pkt = av_packet_alloc();
    caf->data_size = data_size;
    caf->num_bytes = 51;
    caf->num_packets = 3;
    caf->remainder = mode == 4 ? 9 : 2;
    st->duration = 23;
    if (mode == 2 || mode == 0 || mode >= 5) {
        av_add_index_entry(st, mode == 5 ? 19 : 0, -2, 0, 0, AVINDEX_KEYFRAME);
        av_add_index_entry(st, 4, mode == 6 ? 0x80000001LL : 4, 0, 0, 0);
        av_add_index_entry(st, 17, mode == 6 ? 0x100000001LL : 17, 0, 0, AVINDEX_KEYFRAME);
    }
    printf("P %d %d %d\n", mode, data_size, fault);
    for (int i = 0; i < 5; ++i) {
        if (fault == 1)
            av_max_alloc(1);
        in.fault_after_read = fault == 2;
        int rc = ff_caf_demuxer.read_packet(s, pkt);
        av_max_alloc(SIZE_MAX);
        state(s, rc);
        dump_packet(pkt);
        av_packet_unref(pkt);
        if (rc < 0)
            break;
    }
    in.fault_after_read = 0;
    for (unsigned i = 0; i < 6; ++i) {
        const int64_t targets[] = {-1, 0, 4, 6, 100000, 17};
        for (int flags = 0; flags < 6; ++flags) {
            in.forbid_seek = i == 4;
            int rc = ff_caf_demuxer.read_seek(s, 0, targets[i], flags);
            printf("S %"PRId64" %d ", targets[i], flags);
            state(s, rc);
        }
    }
    av_packet_free(&pkt);
    close_context(s);
}

static int public_packets(const char *path)
{
    AVFormatContext *s = NULL;
    AVPacket *pkt = av_packet_alloc();
    int rc = avformat_open_input(&s, path, av_find_input_format("caf"), NULL);
    if (rc < 0) return 2;
    AVStream *st = s->streams[0];
    for (int i = 0; i < avformat_index_get_entries_count(st); ++i) {
        const AVIndexEntry *e = avformat_index_get_entry(st, i);
        printf("index %d %"PRId64" %"PRId64" %d %d %d\n",
               i, e->pos, e->timestamp, e->flags, e->size, e->min_distance);
    }
    while (av_read_frame(s, pkt) >= 0) {
        dump_packet(pkt);
        av_packet_unref(pkt);
    }
    for (int i = 0; i < avformat_index_get_entries_count(st); ++i) {
        int64_t ts = avformat_index_get_entry(st, i)->timestamp;
        for (int delta = 0; delta <= 1; ++delta) {
            for (int flags = 0; flags <= 5; ++flags) {
                if (flags & AVSEEK_FLAG_BYTE) continue;
                rc = av_seek_frame(s, 0, ts + delta, flags);
                printf("seek %"PRId64" %d = %d\n", ts + delta, flags, rc);
                if (rc >= 0 && av_read_frame(s, pkt) >= 0) {
                    dump_packet(pkt);
                    av_packet_unref(pkt);
                }
            }
        }
    }
    av_packet_free(&pkt);
    avformat_close_input(&s);
    return 0;
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc > 1) return public_packets(argv[1]);
    for (int mode = 0; mode < 4; ++mode) {
        for (int cut = 0; cut <= 34; ++cut)
            tables(mode, cut, 99, 0, cut & 1, 4, 2);
        for (int declared = -1; declared < 39; declared += 3)
            tables(mode, -1, declared, 0, 1, 4, 2);
        tables(mode, -1, 99, 0, 1, 4, 2);
        tables(mode, -1, 99, 1, 0, 4, 2);
        tables(mode, -1, 99, 0, 1, UINT64_MAX, 1);
        tables(mode, -1, 99, 0, 0, 0x80000000ULL, 1);
        tables(mode, -1, 99, 0, 0, 0, 1);
        tables(mode, -1, 99, 0, 0, 4, 0x80000001);
    }
    tables(4, -1, 99, 0, 1, 4, 2);
    tables(7, -1, 99, 0, 1, 0, 0);
    tables(8, -1, 99, 0, 1, 4, 1);
    tables(8, 28, 99, 0, 0, 4, 1);
    const int extents[] = {-1, 0, 1, 5, 25, 89, 2000};
    for (int mode = 0; mode < 5; ++mode)
        for (size_t i = 0; i < sizeof(extents) / sizeof(*extents); ++i)
            for (int fault = 0; fault < 3; ++fault)
                packets(mode, extents[i], fault);
    packets(5, 89, 0);
    packets(6, 89, 0);
    return 0;
}
