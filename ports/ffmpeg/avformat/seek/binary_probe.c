/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Drive the public binary timestamp-search functions with a sparse demuxer.
 * Both the requested byte and the actual keyframe byte are observable. */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/avformat_internal.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/mem.h"
#include "libavutil/mathematics.h"

typedef struct Point { int64_t pos, ts; } Point;
typedef struct Layout {
    const char *name;
    int n;
    int64_t size;
    Point points[8];
} Layout;

static const Layout layouts[] = {
    {"empty", 0, 4200},
    {"one", 1, 7, {{2, 17}}},
    {"dense", 7, 8141, {{7,-73},{30,-41},{86,-6},{155,2},{213,11},{669,32},{5301,43}}},
    {"sparse", 5, 65133, {{0,0},{1017,38},{9057,40},{35000,91},{35001,191}}},
    {"plateau", 6, 26018, {{0,2},{23,2},{1009,5},{3000,5},{7611,9},{9103,9}}},
    {"wide", 5, INT64_C(1)<<51, {{18,-INT64_C(4000000000)}, {INT64_C(1)<<36,-65536},
        {(INT64_C(1)<<43)+1,7},{INT64_C(1)<<48,INT64_C(2000000000)},
        {(INT64_C(1)<<51)-1,INT64_C(5000000000)}}},
};

typedef struct Trial {
    const Layout *layout;
    int64_t pos;
    int calls, fail_read, size_error, fail_seek, move_io, switch_reader;
} Trial;

static FFInputFormat demuxer;
static AVFormatContext *active;
static int media_mode, binary_calls, search_calls;

static int64_t stamp(AVFormatContext *s, int stream, int64_t *pos, int64_t limit, int variant)
{
    Trial *t = s->opaque;
    int64_t request = *pos, raw = AV_NOPTS_VALUE;
    ++t->calls;
    if (t->fail_read != t->calls) {
        for (int i = 0; i < t->layout->n; ++i) {
            Point p = t->layout->points[i];
            if (p.pos < request || p.pos > limit)
                continue;
            *pos = p.pos;
            raw = p.ts;
            break;
        }
    }
    if (raw == AV_NOPTS_VALUE)
        *pos = request + 3; /* even a failed probe can move its in/out position */
    else if (t->move_io)
        avio_seek(s->pb, *pos, SEEK_SET);
    printf("read %d %d %"PRId64" %"PRId64" -> %"PRId64" %"PRId64"\n",
           variant, stream, request, limit, *pos, raw);
    return raw;
}

static int64_t first(AVFormatContext *s, int stream, int64_t *pos, int64_t limit)
{
    return stamp(s, stream, pos, limit, 1);
}
static int64_t second(AVFormatContext *s, int stream, int64_t *pos, int64_t limit)
{
    return stamp(s, stream, pos, limit, 2);
}

static void diagnostic(void *ctx, int level, const char *fmt, va_list args)
{
    if (!media_mode && (!active || ctx != active))
        return;
    char line[512];
    vsnprintf(line, sizeof(line), fmt, args);
    if (media_mode) {
        binary_calls += !strncmp(line, "read_seek: ", 11);
        search_calls += !strncmp(line, "gen_seek: ", 10);
        return;
    }
    printf("log %d %s", level, line);
    Trial *t = active->opaque;
    if (t->switch_reader && !strncmp(fmt, "using cached", 12))
        demuxer.read_timestamp = second;
    if (t->switch_reader && !strncmp(fmt, "gen_seek", 8))
        demuxer.read_timestamp = first;
}

static int input(void *opaque, uint8_t *dst, int n)
{
    Trial *t = opaque;
    if (t->pos >= t->layout->size)
        return AVERROR_EOF;
    n = FFMIN(n, t->layout->size - t->pos);
    memset(dst, 0, n);
    t->pos += n;
    return n;
}
static int64_t seek_io(void *opaque, int64_t off, int how)
{
    Trial *t = opaque;
    int64_t ret;
    if (t->size_error)
        ret = AVERROR(ENOSYS);
    else if (how == AVSEEK_SIZE)
        ret = t->layout->size;
    else if (how == SEEK_END && off == -1)
        ret = t->layout->size - 1;
    else if (how != SEEK_SET || t->fail_seek || off < 0 || off > t->layout->size)
        ret = AVERROR(EIO);
    else
        ret = off;
    if (ret >= 0 && how != AVSEEK_SIZE)
        t->pos = ret;
    printf("io %d %"PRId64" -> %"PRId64"\n", how, off, ret);
    return ret;
}

static AVFormatContext *context(Trial *t, int cache, int wrap)
{
    AVFormatContext *s = avformat_alloc_context();
    demuxer.p.name = "seek-trace";
    demuxer.read_timestamp = first;
    s->iformat = &demuxer.p;
    s->opaque = t;
    s->pb = avio_alloc_context(av_malloc(61), 61, 0, t, input, NULL, seek_io);
    s->pb->direct = 1;
    ffformatcontext(s)->data_offset = t->layout->n ? t->layout->points[0].pos : 0;
    for (int i = 0; i < 3; ++i) {
        const int rate[] = {48000,1000,25};
        AVStream *st = avformat_new_stream(s, NULL);
        st->time_base = (AVRational){1,rate[i]};
        ffstream(st)->cur_dts = 30 + i;
        ffstream(st)->last_IP_pts = 96 + i;
        ffstream(st)->skip_samples = 401 + i;
        if (i != 1)
            continue;
        st->pts_wrap_bits = 8;
        ffstream(st)->pts_wrap_behavior = wrap;
        ffstream(st)->pts_wrap_reference = wrap > 0 ? 9000000000LL : -9000000000LL;
        for (int j = 0; cache && j < t->layout->n; ++j) {
            if (cache == 2 && !(j & 1))
                continue;
            Point p = t->layout->points[j];
            int gap = j == 0 && cache == 3 ? p.pos : FFMIN(9, p.pos);
            av_add_index_entry(st, p.pos, p.ts, 4, gap,
                               cache == 3 && (j & 1) ? 0 : AVINDEX_KEYFRAME);
        }
    }
    return active = s;
}

static void finish(AVFormatContext *s)
{
    printf("end pos=%"PRId64" calls=%d reader=%d", avio_tell(s->pb), ((Trial *)s->opaque)->calls,
           demuxer.read_timestamp == first ? 1 : 2);
    for (unsigned i=0;i<s->nb_streams;i++) {
        FFStream *st = ffstream(s->streams[i]);
        printf(" %"PRId64"/%"PRId64"/%d",st->cur_dts,st->last_IP_pts,st->skip_samples);
    }
    putchar('\n');
    active = NULL;
    av_freep(&s->pb->buffer);
    avio_context_free(&s->pb);
    avformat_free_context(s);
}

static void last_trial(const Layout *l, int stream, int mode, int outputs)
{
    Trial t = {.layout=l, .move_io=mode%2, .fail_read=mode==2?1:0, .size_error=mode==3};
    AVFormatContext *s = context(&t, 0, -1);
    int64_t ts = 1234567, pos = 98765;
    printf("case last %s stream=%d mode=%d outputs=%d\n", l->name,stream,mode,outputs);
    int rc = ff_find_last_ts(s, stream, outputs & 1 || outputs == 4 ? &ts : NULL,
                            outputs == 4 ? &ts : outputs & 2 ? &pos : NULL, second);
    printf("result %d %"PRId64" %"PRId64"\n",rc,ts,pos);
    finish(s);
}

static void trial(const Layout *l, int frame, int mode, int choice, int direction, int wrap, int stream)
{
    Trial t = {.layout=l, .move_io=mode%2, .fail_read=mode==4?2:0, .fail_seek=mode==5,
               .switch_reader=1};
    AVFormatContext *s = context(&t, frame ? mode%4 : 0, wrap);
    const Point none = {0,0}, a=l->n?l->points[0]:none, b=l->n?l->points[l->n-1]:none;
    const int64_t shift = stream < 0 ? 0 : wrap * 256;
    const int64_t ts0=a.ts+shift, ts1=b.ts+shift;
    const int64_t choices[] = {AV_NOPTS_VALUE,ts0-1,ts0,ts0+1,ts0+(ts1-ts0)/2,ts1-1,ts1,ts1+1};
    const int64_t target=choices[choice];
    const int flags=direction | (choice&1 ? AVSEEK_FLAG_ANY : 0);
    int64_t found = INT64_C(0x42abcdef);
    printf("case %s %s stream=%d mode=%d target=%"PRId64" flags=%d wrap=%d\n",
           frame ? "frame" : "search",l->name,stream,mode,target,flags,wrap);
    if (frame) {
        int rc=ff_seek_frame_binary(s,stream,target,flags);
        printf("result %d\n",rc);
    } else {
        int64_t low = mode==5 ? -17 : a.pos, high = b.pos;
        int64_t fence=mode==3 ? high - FFMIN(high-low,57) : high;
        int64_t rc=ff_gen_search(s,stream,target,low,high,fence,
                                mode & 1 || mode>=4 ? ts0 : AV_NOPTS_VALUE,
                                mode & 2 || mode>=4 ? ts1 : AV_NOPTS_VALUE,
                                flags,&found,second);
        printf("result %"PRId64" %"PRId64"\n",rc,found);
    }
    finish(s);
}

static int public_media(const char *path)
{
    AVFormatContext *s = NULL;
    AVPacket *packet = av_packet_alloc();
    int seeks = 0, packets = 0;
    media_mode = 1;
    if (avformat_open_input(&s, path, NULL, NULL) < 0 || avformat_find_stream_info(s, NULL) < 0)
        return 2;
    for (unsigned i = 0; i < s->nb_streams; ++i) {
        const AVStream *st = s->streams[i];
        if (st->codecpar->codec_type != AVMEDIA_TYPE_AUDIO && st->codecpar->codec_type != AVMEDIA_TYPE_VIDEO)
            continue;
        const int64_t start = st->start_time == AV_NOPTS_VALUE ? 0 : st->start_time;
        int64_t span = st->duration;
        if (span <= 0)
            span = av_rescale_q(s->duration > 0 ? s->duration : 4 * AV_TIME_BASE, AV_TIME_BASE_Q, st->time_base);
        const int eighths[] = {2, 7, 0, 5, 3, 8, 1, 6};
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(eighths); ++j) {
            const int64_t ts = start + av_rescale(span, eighths[j], 8);
            const int flags = (j & 1 ? AVSEEK_FLAG_BACKWARD : 0) | (j & 2 ? AVSEEK_FLAG_ANY : 0);
            int rc = j & 4 ? avformat_seek_file(s, i, INT64_MIN, ts, INT64_MAX, flags)
                           : av_seek_frame(s, i, ts, flags);
            printf("seek %u %"PRId64" %d %d %"PRId64"\n", i, ts, flags, rc, avio_tell(s->pb));
            if (rc < 0)
                continue;
            seeks++;
            for (unsigned k = 0; k < 3; ++k) {
                rc = av_read_frame(s, packet);
                if (rc < 0) {
                    printf("read %d\n",rc);
                    break;
                }
                printf("packet %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d %d\n",
                       packet->stream_index, packet->size, packet->pos, packet->pts, packet->dts,
                       packet->duration, packet->flags, packet->side_data_elems);
                fwrite(packet->data, 1, packet->size, stdout);
                for (int n = 0; n < packet->side_data_elems; ++n) {
                    const AVPacketSideData *side = &packet->side_data[n];
                    printf("side %d %zu\n", side->type, side->size);
                    fwrite(side->data, 1, side->size, stdout);
                }
                putchar('\n');
                packets++;
                av_packet_unref(packet);
            }
        }
    }
    printf("\ncoverage %d %d %d %d\n", binary_calls, search_calls, seeks, packets);
    av_packet_free(&packet);
    avformat_close_input(&s);
    return 0;
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(diagnostic);
    if (argc == 2)
        return public_media(argv[1]);
    for (unsigned j=0;j<FF_ARRAY_ELEMS(layouts);j++) {
        const Layout *l=&layouts[j];
        for(int mode=0;mode<4;mode++) for(int output=0;output<5;output++) {
            last_trial(l,1,mode,output);
            last_trial(l,-1,mode,output);
        }
        for (int f=0;f<2;f++) for(int mode=0;mode<6;mode++)
            for(int k=0;k<8;k++) for(int backward=0;backward<2;backward++)
                trial(l,f,mode,k,backward,(k%3)-1,mode==4 && k==7 ? -1 : 1);
    }
    return 0;
}
