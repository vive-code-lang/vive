/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Read an explicitly selected stream after a public libavformat seek. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"

int main(int argc, char **argv)
{
    AVFormatContext *s = NULL;
    AVPacket *pkt = av_packet_alloc();
    int ret = 1;
    if (argc != 6 || !pkt)
        goto done;
    int track = atoi(argv[2]);
    int64_t time = strtoll(argv[3], NULL, 10);
    int flags = atoi(argv[4]);
    if (avformat_open_input(&s, argv[1], NULL, NULL) < 0 ||
        avformat_find_stream_info(s, NULL) < 0 || (unsigned)track >= s->nb_streams)
        goto done;
    int result = strcmp(argv[5], "file") ?
        av_seek_frame(s, track, time, flags) :
        avformat_seek_file(s, track, INT64_MIN, time, INT64_MAX, flags);
    printf("seek %d\n", result);
    if (result < 0)
        goto done;
    for (int n = 0; n < 4 && av_read_frame(s, pkt) >= 0; ) {
        if (pkt->stream_index == track) {
            printf("%"PRId64" %"PRId64" %"PRId64" %"PRId64" %d %d ",
                   pkt->pos, pkt->pts, pkt->dts, pkt->duration, pkt->flags, pkt->size);
            for (int i = 0; i < pkt->size; ++i)
                printf("%02x", pkt->data[i]);
            putchar('\n');
            ++n;
        }
        av_packet_unref(pkt);
    }
    ret = 0;
done:
    av_packet_free(&pkt);
    avformat_close_input(&s);
    return ret;
}
