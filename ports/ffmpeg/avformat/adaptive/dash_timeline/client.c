/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include "libavformat/avformat.h"
#include "libavutil/crc.h"
#include "libavutil/log.h"

static void read_packets(AVFormatContext *s, int count)
{
    AVPacket *p = av_packet_alloc();
    for (int i = 0; i < count; i++) {
        int rc = av_read_frame(s, p);
        if (rc < 0) {
            printf("end %d\n", rc);
            break;
        }
        printf("pkt %d %"PRId64" %"PRId64" %"PRId64" %d %08x\n", p->stream_index,
               p->pts, p->dts, p->duration, p->size,
               av_crc(av_crc_get_table(AV_CRC_32_IEEE_LE), 0, p->data, p->size));
        av_packet_unref(p);
    }
    av_packet_free(&p);
}

int main(int argc, char **argv)
{
    AVFormatContext *s = NULL;
    AVDictionary *options = NULL;
    int rc;
    if (argc != 2 && argc != 3)
        return 2;
    av_log_set_level(AV_LOG_QUIET);
    rc = avformat_open_input(&s, argv[1], av_find_input_format("dash"), &options);
    av_dict_free(&options);
    printf("open %d\n", rc);
    if (rc < 0)
        return 0;
    rc = avformat_find_stream_info(s, NULL);
    printf("info %d streams %u programs %u duration %"PRId64"\n",
           rc, s->nb_streams, s->nb_programs, s->duration);
    for (unsigned i = 0; i < s->nb_streams; i++) {
        const AVStream *st = s->streams[i];
        const AVDictionaryEntry *entry = NULL;
        printf("stream %u %d %d %d %d\n", i, st->codecpar->codec_id, st->disposition,
               st->time_base.num, st->time_base.den);
        while ((entry = av_dict_iterate(st->metadata, entry)))
            printf("tag %s %s\n", entry->key, entry->value);
    }
    read_packets(s, argc == 3 ? 4 : 128);
    if (argc == 3) {
        avformat_close_input(&s);
        return 0;
    }
    for (int i = 0; i < 3; i++) {
        rc = av_seek_frame(s, -1, i * AV_TIME_BASE / 4, AVSEEK_FLAG_BACKWARD);
        printf("seek %d\n", rc);
        if (rc >= 0)
            read_packets(s, 2);
    }
    avformat_close_input(&s);
    return 0;
}
