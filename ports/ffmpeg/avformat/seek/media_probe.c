/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/mathematics.h"

typedef struct Results {
    int seeks, succeeded, packets;
} Results;

static void packets(AVFormatContext *s, AVPacket *pkt, Results *r)
{
    for (int i = 0; i < 3; i++) {
        int rc = av_read_frame(s, pkt);
        printf("read %d", rc);
        if (rc < 0) {
            putchar('\n');
            break;
        }
        r->packets++;
        printf(" stream=%d pos=%"PRId64" pts=%"PRId64" dts=%"PRId64" duration=%"PRId64
               " flags=%d bytes=%d side=%d\n", pkt->stream_index, pkt->pos, pkt->pts, pkt->dts,
               pkt->duration, pkt->flags, pkt->size, pkt->side_data_elems);
        if (pkt->size)
            fwrite(pkt->data, 1, pkt->size, stdout);
        for (int j = 0; j < pkt->side_data_elems; j++) {
            printf("\nside %d %zu\n", pkt->side_data[j].type, pkt->side_data[j].size);
            fwrite(pkt->side_data[j].data, 1, pkt->side_data[j].size, stdout);
        }
        putchar('\n');
        av_packet_unref(pkt);
    }
}

static void seek_and_read(AVFormatContext *s, AVPacket *pkt, Results *r, int api, int stream,
                          int64_t low, int64_t target, int64_t high, int flags)
{
    int rc = api ? avformat_seek_file(s, stream, low, target, high, flags)
                 : av_seek_frame(s, stream, target, flags);
    printf("seek api=%d stream=%d min=%"PRId64" target=%"PRId64" max=%"PRId64" flags=%d -> %d\n",
           api, stream, low, target, high, flags, rc);
    r->seeks++;
    if (rc >= 0) {
        r->succeeded++;
        packets(s, pkt, r);
    }
}

int main(int argc, char **argv)
{
    AVFormatContext *s = NULL;
    AVPacket *pkt = av_packet_alloc();
    Results r = {0};
    if ((argc != 2 && argc != 3) || !pkt)
        return 2;
    av_log_set_level(AV_LOG_QUIET);
    AVDictionary *options = NULL;
    if (argc == 3)
        av_dict_set_int(&options, "blocksize", strtol(argv[2], NULL, 10), 0);
    int rc = avformat_open_input(&s, argv[1], NULL, &options);
    av_dict_free(&options);
    if (rc < 0) {
        printf("open %d\n", rc);
        av_packet_free(&pkt);
        return 1;
    }
    int info = avformat_find_stream_info(s, NULL);
    const FFInputFormat *format = ffifmt(s->iformat);
    printf("format %s streams=%u info=%d duration=%"PRId64" flags=%d seek=%d seek2=%d timestamp=%d\n",
           s->iformat->name, s->nb_streams, info, s->duration, s->iformat->flags,
           !!format->read_seek, !!format->read_seek2, !!format->read_timestamp);
    packets(s, pkt, &r);
    for (unsigned i = 0; i < s->nb_streams; i++) {
        AVStream *st = s->streams[i];
        int64_t first = st->start_time == AV_NOPTS_VALUE ? 0 : st->start_time;
        int64_t duration = st->duration;
        if (duration <= 0 && s->duration > 0)
            duration = av_rescale_q(s->duration, AV_TIME_BASE_Q, st->time_base);
        if (duration <= 0)
            duration = 30;
        int64_t mid = first + duration / 2;
        printf("stream %u type=%d codec=%d start=%"PRId64" duration=%"PRId64
               " tb=%d/%d entries=%d\n", i, st->codecpar->codec_type, st->codecpar->codec_id,
               st->start_time, st->duration, st->time_base.num, st->time_base.den,
               avformat_index_get_entries_count(st));
        seek_and_read(s, pkt, &r, 0, i, 0, first, 0, AVSEEK_FLAG_BACKWARD);
        seek_and_read(s, pkt, &r, 0, i, 0, mid, 0, 0);
        seek_and_read(s, pkt, &r, 0, i, 0, mid + 1, 0, AVSEEK_FLAG_ANY | AVSEEK_FLAG_BACKWARD);
        seek_and_read(s, pkt, &r, 1, i, mid, mid, mid, 0);
        seek_and_read(s, pkt, &r, 1, i, first, mid, first + duration, AVSEEK_FLAG_ANY);
        seek_and_read(s, pkt, &r, 1, i, mid + 1, mid, mid + 2, 0);
    }
    int64_t global = s->duration > 0 ? s->duration / 3 : 1000000;
    seek_and_read(s, pkt, &r, 0, -1, 0, global, 0, AVSEEK_FLAG_BACKWARD);
    seek_and_read(s, pkt, &r, 1, -1, INT64_MIN, global, INT64_MAX, 0);
    int64_t length = avio_size(s->pb);
    seek_and_read(s, pkt, &r, 0, -1, 0, length > 0 ? length / 2 : 17, 0, AVSEEK_FLAG_BYTE);
    int flushed = avformat_flush(s);
    printf("flush %d\n", flushed);
    packets(s, pkt, &r);
    printf("summary %d %d %d\n", r.seeks, r.succeeded, r.packets);
    av_packet_free(&pkt);
    avformat_close_input(&s);
    return 0;
}
