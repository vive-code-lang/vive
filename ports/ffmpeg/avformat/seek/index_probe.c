/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavformat/avformat.h"
#include "libavformat/avformat_internal.h"
#include "libavformat/avio_internal.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/mem.h"

static void dump(AVStream *st)
{
    int count = avformat_index_get_entries_count(st);
    printf(" n%d", count);
    for (int i = 0; i < count; i++) {
        const AVIndexEntry *e = avformat_index_get_entry(st, i);
        printf(" %"PRId64"/%"PRId64"/%d/%d/%d", e->timestamp, e->pos, e->size, e->min_distance, e->flags);
    }
    putchar('\n');
}

/* A reader can leave both discard-marked and non-key entries in a public index.
 * Enumerate every combination on short arrays, including equal and intervening timestamps. */
static void searches(void)
{
    for (int n = 0; n <= 5; n++) {
        AVFormatContext *s = avformat_alloc_context();
        AVStream *st = avformat_new_stream(s, NULL);
        FFStream *si = ffstream(st);
        for (int i = 0; i < n; i++)
            av_add_index_entry(st, i * 11, i * 3 - 2, 2, 0, AVINDEX_KEYFRAME);
        for (int mask = 0; mask < 1 << (2 * n); mask++) {
            for (int i = 0; i < n; i++)
                si->index_entries[i].flags = (mask >> (2 * i)) & 3;
            for (int ts = -4; ts <= 15; ts++) {
                for (int flags = 0; flags < 8; flags++) {
                    int i = ff_index_search_timestamp(si->index_entries, n, ts, flags);
                    int public = av_index_search_timestamp(st, ts, flags);
                    const AVIndexEntry *entry = avformat_index_get_entry_from_timestamp(st, ts, flags);
                    if (public != i || !!entry != (i >= 0) ||
                        (entry && entry != avformat_index_get_entry(st, i)))
                        abort();
                    printf("s %d %x %d %d %d\n", n, mask, ts, flags, i);
                }
            }
        }
        avformat_free_context(s);
    }
}

static void changes(int wrap, int fault)
{
    const int64_t ts[] = {
        9, -2, 5, 2, -2, 7, 1, 10, 5, -13, INT64_MIN, RELATIVE_TS_BASE + 7, RELATIVE_TS_BASE + 1,
        RELATIVE_TS_BASE - (1LL << 48) + 1, 0, -2, 4, 7, 8, 11, 6, 5, 0, 3, 1
    };
    AVFormatContext *s = avformat_alloc_context();
    AVStream *st = avformat_new_stream(s, NULL);
    FFStream *si = ffstream(st);
    si->pts_wrap_behavior = wrap;
    si->pts_wrap_reference = 3;
    st->pts_wrap_bits = 5;
    for (int i = 0; i < FF_ARRAY_ELEMS(ts); i++) {
        if (fault && i >= 5 && i <= 10)
            av_max_alloc(1);
        int size = i == 15 ? -1 : i == 16 ? 0x40000000 : 2 * i;
        int rc = av_add_index_entry(st, i % 5 ? 17 + i * 5 : 7, ts[i], size, i % 7, i & 1);
        av_max_alloc(SIZE_MAX);
        printf("a %d %d %d %d", wrap, fault, i, rc);
        dump(st);
        if (i == 12 || i == 19) {
            s->max_index_size = (i == 12 ? 6 : 2) * sizeof(AVIndexEntry);
            ff_reduce_index(s, 0);
            dump(st);
        }
    }
    printf("outside %d %d\n", !!avformat_index_get_entry(st, -1), !!avformat_index_get_entry(st, INT_MAX));
    avformat_free_context(s);
}

static void buffering(const char *url, int streams, int tolerance, int fault)
{
    AVFormatContext *s = avformat_alloc_context();
    s->url = av_strdup(url);
    s->pb = avio_alloc_context(av_malloc(37), 37, 0, NULL, NULL, NULL, NULL);
    FFIOContext *io = ffiocontext(s->pb);
    io->short_seek_threshold = -5;
    for (int i = 0; i < streams; i++) {
        AVStream *st = avformat_new_stream(s, NULL);
        st->time_base = (AVRational){i + 1, (i + 1) * 1000};
        for (int j = 0; j < 6; j++) {
            int bytes = j == 2 ? (1 << 23) : j == 4 ? 0x3fffffff : 5 * (i + j + 1);
            int64_t pos = i * 353 + j * 19 + (j == 3 ? (1 << 23) : 0);
            av_add_index_entry(st, pos, i * 7 + j * (i + 3), bytes, 0, AVINDEX_KEYFRAME);
        }
    }
    if (fault)
        av_max_alloc(1);
    ff_configure_buffers_for_index(s, tolerance);
    av_max_alloc(SIZE_MAX);
    printf("b %s %d %d %d %d %d\n", url, streams, tolerance, fault, s->pb->buffer_size, io->short_seek_threshold);
    if (streams) {
        s->streams[0]->time_base.num = 5;
        s->streams[0]->time_base.den = 13;
        avpriv_update_cur_dts(s, s->streams[0], -19);
        printf("d");
        for (int i = 0; i < streams; i++)
            printf(" %"PRId64, ffstream(s->streams[i])->cur_dts);
        putchar('\n');
    }
    av_freep(&s->pb->buffer);
    avio_context_free(&s->pb);
    avformat_free_context(s);
}

int main(void)
{
    const char *urls[] = {"file:x", "pipe:0", "cache:x", "http://example.invalid/", "unknownscheme://x"};
    av_log_set_level(AV_LOG_QUIET);
    searches();
    for (int wrap = -1; wrap <= 1; wrap++)
        for (int fault = 0; fault < 2; fault++)
            changes(wrap, fault);
    for (int u = 0; u < FF_ARRAY_ELEMS(urls); u++)
        for (int streams = 0; streams <= 3; streams++)
            for (int tolerance = 0; tolerance <= 20000; tolerance += 4000)
                for (int fault = 0; fault < 2; fault++)
                    buffering(urls[u], streams, tolerance, fault);
    return 0;
}
