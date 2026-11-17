/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavformat/avformat.h"

static void packet(const AVPacket *p)
{
    printf("%d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d %d ",
           p->stream_index, p->pts, p->dts, p->duration, p->pos, p->flags, p->size);
    for (int i = 0; i < p->size; i++)
        printf("%02x", p->data[i]);
    putchar('\n');
}

int main(int argc, char **argv)
{
    AVFormatContext *s = NULL;
    AVPacket *p = av_packet_alloc(), *held = av_packet_alloc();
    int stream, flags, ret;
    int64_t target;
    if (argc != 5 || !p || !held || avformat_open_input(&s, argv[1], NULL, NULL) < 0)
        return 1;
    stream = atoi(argv[2]);
    target = strtoll(argv[3], NULL, 10);
    flags = atoi(argv[4]);
    s->flags |= AVFMT_FLAG_NOPARSE | AVFMT_FLAG_NOFILLIN;
    if (av_read_frame(s, p) < 0 || !p->buf)
        return 1;
    av_packet_move_ref(held, p);
    for (int i = 0; i < 2; i++) {
        ret = i ? avformat_seek_file(s, stream, INT64_MIN, target, target, flags)
                : av_seek_frame(s, stream, target, flags);
        printf("seek %d %d\n", i, ret);
        if (ret < 0)
            continue;
        for (int j = 0; j < 4; j++) {
            if ((ret = av_read_frame(s, p)) < 0) {
                printf("read %d\n", ret);
                break;
            }
            packet(p);
            av_packet_unref(p);
        }
    }
    puts("held");
    packet(held);
    avformat_close_input(&s);
    puts("closed");
    packet(held);
    av_packet_free(&held);
    av_packet_free(&p);
    return 0;
}
