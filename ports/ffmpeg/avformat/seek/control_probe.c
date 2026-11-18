/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat_internal.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/mem.h"

typedef struct Source {
    int64_t size, pos;
    int fail_io, calls, refusals, range_result, reads, key_after;
    FFInputFormat format;
} Source;

static int64_t reposition(void *opaque, int64_t off, int whence)
{
    Source *src = opaque;
    printf(" io %d %"PRId64, whence, off);
    if (whence == AVSEEK_SIZE) return src->size;
    if (src->fail_io || off < 0) return AVERROR(EIO);
    if (whence == SEEK_END) off += src->size;
    if (whence == SEEK_CUR) off += src->pos;
    return src->pos = off;
}

static int old_seek(AVFormatContext *s, int stream, int64_t target, int flags)
{
    Source *src = s->opaque;
    int answer = ++src->calls <= src->refusals ? AVERROR(ENOSYS) : 7;
    printf(" old %d %"PRId64" %d -> %d", stream, target, flags, answer);
    return answer;
}

static int new_seek(AVFormatContext *s, int stream, int64_t lo, int64_t ts, int64_t hi, int flags)
{
    Source *src = s->opaque;
    src->calls++;
    printf(" new %d %"PRId64" %"PRId64" %"PRId64" %d -> %d", stream, lo, ts, hi, flags, src->range_result);
    return src->range_result;
}

static int read_packet(AVFormatContext *s, AVPacket *pkt)
{
    Source *src = s->opaque;
    int i = src->reads++;
    if (!i) return AVERROR(EAGAIN);
    if (i > src->key_after + 1) return AVERROR_EOF;
    if (av_new_packet(pkt, 4) < 0) return AVERROR(ENOMEM);
    memset(pkt->data, i & 255, pkt->size);
    pkt->stream_index = s->nb_streams == 2 && i == 2 ? 1 : 0;
    pkt->pts = pkt->dts = i + 10;
    pkt->duration = 1;
    pkt->pos = i * 128;
    if (i == src->key_after) {
        pkt->flags |= AV_PKT_FLAG_KEY;
        av_add_index_entry(s->streams[0], pkt->pos, pkt->pts, 4, 0, AVINDEX_KEYFRAME);
    }
    return 0;
}

static AVFormatContext *context(Source *src, unsigned n, int old, int ranged, int fmtflags)
{
    AVFormatContext *s = avformat_alloc_context();
    src->size = 65536;
    src->format.p.name = "seek-control-probe";
    src->format.p.flags = fmtflags;
    src->format.read_packet = read_packet;
    src->format.read_seek = old ? old_seek : NULL;
    src->format.read_seek2 = ranged ? new_seek : NULL;
    s->iformat = &src->format.p;
    s->opaque = src;
    s->flags |= AVFMT_FLAG_NOFILLIN | AVFMT_FLAG_NOPARSE;
    s->pb = avio_alloc_context(av_malloc(64), 64, 0, src, NULL, NULL, reposition);
    s->pb->direct = 1;
    ffformatcontext(s)->data_offset = 100;
    s->max_probe_packets = 731;
    for (unsigned i = 0; i < n; i++) {
        AVStream *st = avformat_new_stream(s, NULL);
        FFStream *sti = ffstream(st);
        st->time_base = (AVRational){ 1001, 30000 };
        st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
        st->codecpar->codec_id = AV_CODEC_ID_RAWVIDEO;
        st->codecpar->width = 32;
        st->codecpar->height = 16;
        sti->first_dts = i ? 71 : AV_NOPTS_VALUE;
        sti->cur_dts = 18;
        sti->last_IP_pts = 19;
        sti->last_dts_for_order_check = 20;
        sti->skip_samples = 39;
        sti->probe_packets = 51;
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(sti->pts_buffer); j++)
            sti->pts_buffer[j] = 180 + j;
    }
    return s;
}

static void report(AVFormatContext *s, int result)
{
    Source *src = s->opaque;
    FormatContextInternal *fci = ff_fc_internal(s);
    printf(" result %d calls %d reads %d pos %"PRId64" reposition %d queued %d",
           result, src->calls, src->reads, avio_tell(s->pb), s->io_repositioned, !!fci->raw_packet_buffer.head);
    for (unsigned i = 0; i < s->nb_streams; i++) {
        FFStream *st = ffstream(s->streams[i]);
        unsigned mask = 0;
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(st->pts_buffer); j++)
            if (st->pts_buffer[j] == AV_NOPTS_VALUE) mask |= 1u << j;
        printf(" stream %u/%d/%"PRId64"/%"PRId64"/%"PRId64"/%d/%"PRId64"/%x/%d",
               i, !!st->parser, st->last_IP_pts, st->last_dts_for_order_check, st->cur_dts,
               st->probe_packets, (int64_t)st->skip_samples, mask, st->nb_index_entries);
    }
    puts("");
}

static void release(AVFormatContext *s)
{
    av_freep(&s->pb->buffer);
    avio_context_free(&s->pb);
    avformat_free_context(s);
}

static void attach(AVFormatContext *s)
{
    AVStream *st = s->streams[0];
    st->disposition |= AV_DISPOSITION_ATTACHED_PIC;
    if (av_new_packet(&st->attached_pic, 3) < 0) abort();
    memcpy(st->attached_pic.data, "pic", 3);
}

static void routes(void)
{
    static const int64_t x[][3] = {
        { INT64_MIN, -123456, INT64_MAX }, { -101, -95, -89 }, { 1, 8, 12 },
        { 1, 3, 12 }, { 7, 7, 7 }, { 6, 7, 7 }, { 8, 7, 10 }, { INT64_MIN, 0, 9 },
    };
    for (int mode = 0; mode < 4; mode++) {
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(x); i++) {
            for (int n = 1; n <= 2; n++) {
                Source q = { .refusals = i % 3, .range_result = i % 3 == 0 ? AVERROR(EIO) : 9 };
                AVFormatContext *s = context(&q, n, mode & 1, mode & 2, AVFMT_NOGENSEARCH | AVFMT_NOBINSEARCH);
                s->seek2any = i % 2;
                attach(s);
                int stream = i == 6 ? -2 : i == 7 ? n : i % 2 ? 0 : -1;
                int flags = AVSEEK_FLAG_BACKWARD | ((i & 2) ? AVSEEK_FLAG_FRAME : 0);
                printf("file %d %u %d", mode, i, n);
                int result = avformat_seek_file(s, stream, x[i][0], x[i][1], x[i][2], flags);
                report(s, result);
                release(s);
            }
        }
        for (int i = 0; i < 4; i++) {
            Source q = { .range_result = 4 };
            AVFormatContext *s = context(&q, 1, mode & 1, mode & 2, AVFMT_NOGENSEARCH | AVFMT_NOBINSEARCH);
            s->seek2any = i & 2;
            attach(s);
            printf("frame %d %d", mode, i);
            int r = av_seek_frame(s, i & 2 ? 0 : -1, -123456, i & 1);
            report(s, r);
            release(s);
        }
    }
    Source q = { 0 };
    AVFormatContext *s = context(&q, 1, 0, 1, AVFMT_NOGENSEARCH);
    attach(s);
    printf("picture-oom");
    av_max_alloc(1);
    int r = av_seek_frame(s, 0, 4, 0);
    av_max_alloc(INT_MAX);
    report(s, r);
    release(s);
}

static void byte_and_flush(void)
{
    const int64_t positions[] = { -1, 100, 970, 9999999 };
    for (int mode = 0; mode < 4; mode++)
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(positions); i++) {
            Source q = { 0 };
            AVFormatContext *s = context(&q, 2, 0, 0, mode == 1 ? AVFMT_NO_BYTE_SEEK : 0);
            if (mode == 2) q.fail_io = 1;
            if (mode == 3) q.size = 5;
            printf("byte %d %u", mode, i);
            int result = av_seek_frame(s, -1, positions[i], AVSEEK_FLAG_BYTE);
            report(s, result);
            release(s);
        }
    for (int n = 0; n <= 2; n++) {
        Source q = { 0 };
        AVFormatContext *s = context(&q, n, 0, 0, 0);
        if (n) {
            attach(s);
            if (avformat_queue_attached_pictures(s) < 0) abort();
            ffstream(s->streams[0])->parser = av_parser_init(AV_CODEC_ID_FLAC);
        }
        printf("flush %d", n);
        int r = avformat_flush(s);
        report(s, r);
        release(s);
    }
}

static void generic(void)
{
    for (int i = 0; i < 10; i++) {
        Source q = { .refusals = 1, .key_after = i == 6 || i == 7 ? 1020 : i == 9 ? 0 : 6 };
        AVFormatContext *s = context(&q, 2, i == 8, 0, AVFMT_NOBINSEARCH);
        AVStream *st = s->streams[0];
        if (i == 7) st->codecpar->codec_id = AV_CODEC_ID_CDGRAPHICS;
        if (i != 0 && i != 9) av_add_index_entry(st, 512, 5, 4, 0, AVINDEX_KEYFRAME);
        if (i == 2 || i == 3)
            av_add_index_entry(st, 768, 7, 4, 0, AVINDEX_KEYFRAME);
        if (i == 5) q.fail_io = 1;
        printf("generic %d", i);
        int64_t ts = i == 2 ? -5 : i == 3 ? 5 : 10;
        int r = av_seek_frame(s, 0, ts, i == 2 || i == 3 ? AVSEEK_FLAG_BACKWARD : 0);
        report(s, r);
        release(s);
    }
}

static void intervals(void)
{
    const AVRational rates[] = {{1,1000000},{1001,30000},{1,44100},{7,3},{INT_MAX,INT_MAX-1}};
    const int64_t times[] = {INT64_MIN,-125004,-1,0,1,125004,INT64_MAX};
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(rates); i++)
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(rates); j++)
            for (unsigned t = 0; t < FF_ARRAY_ELEMS(times); t++)
                for (int alias = 0; alias < 5; alias++) {
                    int64_t lo = times[t], ts = times[t], hi = times[t];
                    int64_t *middle = alias == 1 || alias == 4 ? &lo : &ts;
                    int64_t *upper = alias == 2 ? &ts : alias >= 3 ? &lo : &hi;
                    ff_rescale_interval(rates[i], rates[j], &lo, middle, upper);
                    printf("interval %u %u %u %d %"PRId64" %"PRId64" %"PRId64"\n", i,j,t,alias,lo,ts,hi);
                }
}

static void log_message(void *context, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_ERROR)
        vfprintf(stderr, format, args);
}

int main(void)
{
    av_log_set_callback(log_message);
    av_log_set_level(AV_LOG_ERROR);
    routes();
    byte_and_flush();
    generic();
    intervals();
    return 0;
}
