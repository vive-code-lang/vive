/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavformat/avformat.h"
#include "libavutil/mem.h"

static void retained(const AVPacket *p)
{
    printf("%d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d %d ", p->stream_index,
           p->pts, p->dts, p->duration, p->pos, p->flags, p->size);
    for (int i = 0; i < p->size; i++) printf("%02x", p->data[i]);
    for (int i = 0; i < p->side_data_elems; i++) {
        const AVPacketSideData *sd = p->side_data + i;
        printf(" %d:", sd->type);
        for (size_t j = 0; j < sd->size; j++) printf("%02x", sd->data[j]);
    }
    putchar('\n');
}

int main(int argc, char **argv)
{
    AVFormatContext *fmt = NULL;
    AVPacket *p = av_packet_alloc(), **held;
    int count = 0, ret = 0, limit;
    unsigned int tracks;
    if (argc != 3 || !p || avformat_open_input(&fmt, argv[1], NULL, NULL) < 0) return 1;
    fmt->flags |= AVFMT_FLAG_NOPARSE | AVFMT_FLAG_NOFILLIN;
    tracks = fmt->nb_streams;
    held = av_calloc(tracks, sizeof(*held));
    if (!held) return 1;
    limit = atoi(argv[2]);
    while ((!limit || count < limit) && (ret = av_read_frame(fmt, p)) >= 0) {
        int stream = p->stream_index;
        if (!held[stream]) {
            held[stream] = av_packet_alloc();
            if (!held[stream] || !p->buf) return 1;
            av_packet_move_ref(held[stream], p);
        }
        av_packet_unref(p);
        count++;
    }
    if (!limit && (ret != AVERROR_EOF || av_read_frame(fmt, p) != AVERROR_EOF)) return 1;
    av_packet_free(&p);
    printf("read %d\n", count);
    for (unsigned i = 0; i < tracks; ++i) if (held[i]) retained(held[i]);
    avformat_close_input(&fmt);
    puts("closed");
    for (unsigned i = 0; i < tracks; ++i) {
        if (held[i]) retained(held[i]);
        av_packet_free(&held[i]);
    }
    av_free(held);
    return 0;
}
