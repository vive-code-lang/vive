/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/packet_internal.h"
#include "libavformat/avformat_internal.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

#ifdef VIVE_DURATION_ORACLE
void test_original_estimate(AVFormatContext *, int64_t);
static void estimate(AVFormatContext *s, int64_t offset) { test_original_estimate(s, offset); }
#else
#include <stdbool.h>
bool vive_demux_duration_estimate(uint64_t, uint64_t);
static void estimate(AVFormatContext *s, int64_t offset)
{
    if (!vive_demux_duration_estimate((uintptr_t)s, offset)) exit(2);
}
#endif

typedef struct { const AVClass *class; int skip_changes; } Private;

static const AVOption options[] = {
    { "skip_changes", NULL, offsetof(Private, skip_changes), AV_OPT_TYPE_BOOL,
      { .i64 = 0 }, 0, 1, AV_OPT_FLAG_DECODING_PARAM }, { NULL }
};
static const AVClass klass = { .class_name = "duration fixture", .item_name = av_default_item_name,
                              .option = options, .version = LIBAVUTIL_VERSION_INT };

typedef struct {
    int64_t size, pos, old_position;
    int reads, seeks, packets, again, unknown_pts, only_first, failed_window, amount;
} Medium;

typedef struct {
    FFInputFormat fmt;
    AVFormatContext *s;
    Medium io;
} Fixture;

static void require(int ok) { if (!ok) exit(2); }

static int io_read(void *opaque, uint8_t *data, int length)
{
    Medium *m = opaque;
    if (m->pos >= m->size) return AVERROR_EOF;
    int n = FFMIN(m->size - m->pos, length);
    memset(data, (int)(m->pos & 255), n);
    m->pos += n;
    m->reads++;
    return n;
}

static int64_t io_seek(void *opaque, int64_t pos, int whence)
{
    Medium *m = opaque;
    if (whence == AVSEEK_SIZE) { printf("size %"PRId64"\n", m->size); return m->size; }
    if (whence == SEEK_CUR) pos += m->pos;
    if (whence == SEEK_END) pos += m->size;
    printf("seek %"PRId64"\n", pos);
    m->seeks++;
    if (m->failed_window && pos > m->old_position) return AVERROR(EIO);
    if (pos < 0) return AVERROR(EINVAL);
    return m->pos = pos;
}

static int source_packet(AVFormatContext *s, AVPacket *pkt)
{
    Medium *m = s->opaque;
    int64_t at = avio_tell(s->pb);
    int n = FFMIN(m->amount, m->size - at);
    printf("packet at=%"PRId64" skip_changes=%d ", at, ((Private *)s->priv_data)->skip_changes);
    if (m->again) { m->again = 0; puts("again"); return AVERROR(EAGAIN); }
    if (n <= 0) { puts("eof"); return AVERROR_EOF; }
    require(av_new_packet(pkt, n) == 0);
    int size = avio_read(s->pb, pkt->data, n);
    if (size < 0) { printf("io=%d\n", size); av_packet_unref(pkt); return size; }
    pkt->size = size;
    pkt->stream_index = m->only_first ? 0 : m->packets % s->nb_streams;
    pkt->pts = pkt->dts = m->unknown_pts ? AV_NOPTS_VALUE : 4000 + at / m->amount * 10;
    pkt->duration = m->packets & 1 ? 13 : 0;
    pkt->pos = at;
    pkt->flags |= AV_PKT_FLAG_KEY;
    m->packets++;
    printf("st=%d pts=%"PRId64" duration=%"PRId64" size=%d\n", pkt->stream_index, pkt->pts, pkt->duration, size);
    return 0;
}

static void log_duration(void *ctx, int level, const char *format, va_list args)
{
    if (!strncmp(format, "Ignoring outlier", 16) || !strncmp(format, "Estimating duration", 19) ||
        !strncmp(format, "start time for stream", 21) || !strncmp(format, "Skipping duration", 17) ||
        !strncmp(format, "stream %", 8) || !strncmp(format, "format: start_time", 18)) {
        printf("log %d ", level);
        vprintf(format, args);
    }
}

static void begin(Fixture *f, const char *name, const char *format, int64_t size, int seekable)
{
    memset(f, 0, sizeof(*f));
    printf("case %s\n", name);
    f->s = avformat_alloc_context();
    require(f->s != NULL);
    f->fmt = (FFInputFormat){ .p.name = format, .p.flags = size < 0 ? AVFMT_NOFILE : 0,
                              .p.priv_class = &klass, .priv_data_size = sizeof(Private), .read_packet = source_packet };
    AVFormatContext *s = f->s;
    s->iformat = &f->fmt.p;
    s->priv_data = av_mallocz(sizeof(Private));
    require(s->priv_data != NULL);
    *(const AVClass **)s->priv_data = &klass;
    s->opaque = &f->io;
    s->start_time = s->duration = AV_NOPTS_VALUE;
    f->io = (Medium){ .size = size, .amount = 32768, .old_position = 81 };
    s->correct_ts_overflow = 0;
    s->flags |= AVFMT_FLAG_CUSTOM_IO;
    if (size >= 0) {
        s->pb = avio_alloc_context(av_malloc(31), 31, 0, &f->io, io_read, NULL, io_seek);
        require(s->pb && s->pb->buffer);
        s->pb->seekable = seekable ? AVIO_SEEKABLE_NORMAL : 0;
        s->pb->direct = 1;
    }
}

static AVStream *track(Fixture *f, enum AVMediaType kind, int num, int den,
                       int64_t start, int64_t duration, int64_t rate)
{
    AVStream *st = avformat_new_stream(f->s, NULL);
    require(st != NULL);
    st->time_base = (AVRational){num, den};
    st->start_time = start;
    st->duration = duration;
    st->codecpar->codec_type = kind;
    st->codecpar->codec_id = kind == AVMEDIA_TYPE_AUDIO ? AV_CODEC_ID_PCM_S16LE : AV_CODEC_ID_MPEG2VIDEO;
    st->codecpar->sample_rate = 48000;
    st->codecpar->bit_rate = rate;
    av_channel_layout_default(&st->codecpar->ch_layout, 2);
    FFStream *sti = ffstream(st);
    require(sti->info != NULL);
    require(avcodec_parameters_to_context(sti->avctx, st->codecpar) == 0);
    sti->first_dts = AV_NOPTS_VALUE;
    sti->last_IP_pts = 47;
    sti->cur_dts = 23;
    sti->last_dts_for_order_check = 9;
    sti->pts_buffer[0] = 17;
    return st;
}

static void finish(Fixture *f)
{
    AVFormatContext *s = f->s;
    estimate(s, f->io.old_position);
    printf("format start=%"PRId64" span=%"PRId64" rate=%"PRId64" method=%d pos=%"PRId64
           " reads=%d seeks=%d packets=%d\n", s->start_time, s->duration, s->bit_rate,
           s->duration_estimation_method, s->pb ? avio_tell(s->pb) : -1,
           f->io.reads, f->io.seeks, f->io.packets);
    for (int i = 0; i < s->nb_streams; i++) {
        AVStream *st = s->streams[i];
        FFStream *sti = ffstream(st);
        printf(" track %d start=%"PRId64" span=%"PRId64" scale=%d/%d rate=%"PRId64
               " last=%"PRId64" cur=%"PRId64" prev=%"PRId64" order=%"PRId64" delay=%"PRId64" parser=%d\n",
               i, st->start_time, st->duration, st->time_base.num, st->time_base.den,
               st->codecpar->bit_rate, sti->info->last_duration, sti->cur_dts, sti->last_IP_pts,
               sti->last_dts_for_order_check, sti->pts_buffer[0], !!sti->parser);
    }
    for (int i = 0; i < s->nb_programs; i++)
        printf(" program %d %"PRId64" %"PRId64"\n", s->programs[i]->id, s->programs[i]->start_time, s->programs[i]->end_time);
    if (s->pb) {
        av_freep(&s->pb->buffer);
        avio_context_free(&s->pb);
    }
    avformat_free_context(s);
}

static void stream_cases(void)
{
    Fixture f;
    const int64_t na = AV_NOPTS_VALUE;
    for (int d = -1; d <= 1; ++d) {
        begin(&f, "text boundaries around one second", "nut", 700000, 1);
        track(&f, AVMEDIA_TYPE_AUDIO, 1, 1000000, 3000000, 2000000, 0);
        track(&f, AVMEDIA_TYPE_SUBTITLE, 1, 1000000, 2000000 + d, 4000000, 0);
        track(&f, AVMEDIA_TYPE_DATA, 1, 90000, na, 1, 0);
        finish(&f);
    }
    begin(&f, "individual program spans", "private", 1024, 1);
    track(&f, AVMEDIA_TYPE_AUDIO, 1, 1000, 1000, 2000, 0);
    track(&f, AVMEDIA_TYPE_VIDEO, 1, 1000, 23000, 1000, 0);
    for (int i = 0; i < 2; ++i) {
        AVProgram *p = av_new_program(f.s, i + 10);
        require(p != NULL);
        av_program_add_stream_index(f.s, p->id, i);
    }
    finish(&f);
    begin(&f, "unrepresentable end", "private", -1, 0);
    track(&f, AVMEDIA_TYPE_AUDIO, 1, 1000000, INT64_MAX - 7, 20, 0);
    track(&f, AVMEDIA_TYPE_VIDEO, 1, 1000000, INT64_MIN + 17, -300, 0);
    AVProgram *p = av_new_program(f.s, 37);
    av_program_add_stream_index(f.s, p->id, 0);
    av_program_add_stream_index(f.s, p->id, 1);
    finish(&f);
    begin(&f, "no numeric time base", "mpeg", -1, 0);
    track(&f, AVMEDIA_TYPE_DATA, 1, 0, 13, 9, 0);
    finish(&f);
    for (int i = 0; i < 3; i++) {
        begin(&f, "binary64 bit rate at the signed boundary", "private",
              (INT64_C(1) << 56) + (i - 1) * 8192, 1);
        f.s->duration = 62500;
        f.s->bit_rate = 23;
        finish(&f);
    }
}

static void bitrate_cases(void)
{
    Fixture f;
    const int64_t na = AV_NOPTS_VALUE;
    for (int i = 0; i < 5; ++i) {
        begin(&f, "sizes, codec rate and incomplete video", i == 4 ? "mpegts" : "private", 800000, 0);
        if (i == 3) f.s->bit_rate = 32000;
        ffformatcontext(f.s)->data_offset = i == 4 ? 800001 : 723;
        AVStream *st = track(&f, AVMEDIA_TYPE_AUDIO, 1, 44100, na, na, i == 1 ? INT64_MAX - 7 : 0);
        ffstream(st)->avctx->bit_rate = 64000;
        st = track(&f, AVMEDIA_TYPE_VIDEO, 1001, 30000, na, na, i == 2 ? 0 : 42423);
        ffstream(st)->codec_info_nb_frames = 7;
        track(&f, AVMEDIA_TYPE_DATA, 1, 5, na, na, 0);
        finish(&f);
    }
}

static void pts_cases(void)
{
    Fixture f;
    for (int i = 0; i < 8; ++i) {
        begin(&f, "tail probe", i & 1 ? "mpeg" : "mpegts", 3000000, 1);
        AVStream *a = track(&f, AVMEDIA_TYPE_AUDIO, 1, 1000, 1000, AV_NOPTS_VALUE, 0);
        AVStream *b = track(&f, AVMEDIA_TYPE_VIDEO, 1, 1000, AV_NOPTS_VALUE, AV_NOPTS_VALUE, 0);
        ffstream(b)->first_dts = i == 5 ? AV_NOPTS_VALUE : 1003;
        ffstream(a)->parser = av_parser_init(AV_CODEC_ID_MP2);
        if (i == 1) { f.s->duration_probesize = 231840; f.io.again = 1; }
        if (i == 2) { f.s->duration_probesize = 140000; f.io.unknown_pts = 1; }
        if (i == 3) { f.s->duration_probesize = 1; }
        if (i == 4) { f.s->skip_estimate_duration_from_pts = 1; }
        if (i == 5) { f.io.only_first = 1; }
        if (i == 6) { f.io.failed_window = 1; f.s->duration_probesize = 170000; }
        if (i == 7) { a->duration = 122; ffstream(a)->info->last_duration = 1000000; }
        finish(&f);
    }
}

static void media(const char *filename, int64_t budget, int skip)
{
    AVFormatContext *s = avformat_alloc_context();
    s->duration_probesize = budget;
    s->skip_estimate_duration_from_pts = skip;
    require(avformat_open_input(&s, filename, NULL, NULL) == 0);
    require(avformat_find_stream_info(s, NULL) >= 0);
    printf("format %"PRId64" %"PRId64" %"PRId64" method=%d pos=%"PRId64"\n",
           s->start_time, s->duration, s->bit_rate, s->duration_estimation_method, avio_tell(s->pb));
    for (int i = 0; i < s->nb_streams; ++i) {
        const AVStream *st = s->streams[i];
        printf("stream %d %"PRId64" %"PRId64" %d/%d\n",
               i, st->start_time, st->duration, st->time_base.num, st->time_base.den);
    }
    AVPacket *pkt = av_packet_alloc();
    for (int i = 0; i < 4; ++i) {
        int ret = av_read_frame(s, pkt);
        printf("read %d\n", ret);
        if (ret < 0) break;
        printf("st=%d pts=%"PRId64" dts=%"PRId64" span=%"PRId64" size=%d\n",
               pkt->stream_index, pkt->pts, pkt->dts, pkt->duration, pkt->size);
        fwrite(pkt->data, 1, pkt->size, stdout);
        putchar('\n');
        av_packet_unref(pkt);
    }
    av_packet_free(&pkt);
    avformat_close_input(&s);
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(log_duration);
    if (argc == 4) {
        media(argv[1], strtoll(argv[2], NULL, 10), atoi(argv[3]));
    } else {
        stream_cases();
        bitrate_cases();
        pts_cases();
    }
    return 0;
}
