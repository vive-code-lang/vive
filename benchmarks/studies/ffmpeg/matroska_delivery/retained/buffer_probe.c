/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include "libavformat/avformat.h"
#include "libavutil/mem.h"

static void row(const char *tag, const AVPacket *p, int same_block)
{
    printf("%s %d %"PRId64" %td %zu %d %d\n", tag, p->stream_index, p->pts,
           p->data - p->buf->data, p->buf->size, p->size, same_block);
}

int main(int argc, char **argv)
{
    AVFormatContext *fmt = NULL;
    AVPacket *pkt = av_packet_alloc(), **first, **prev;
    int ret;
    if (argc != 2 || !pkt || avformat_open_input(&fmt, argv[1], NULL, NULL) < 0) return 1;
    fmt->flags |= AVFMT_FLAG_NOPARSE | AVFMT_FLAG_NOFILLIN;
    unsigned tracks = fmt->nb_streams;
    first = av_calloc(tracks, sizeof(*first));
    prev = av_calloc(tracks, sizeof(*prev));
    if (!first || !prev) return 1;
    while ((ret = av_read_frame(fmt, pkt)) >= 0) {
        int i = pkt->stream_index;
        if (!pkt->buf || !pkt->data) return 1;
        row("packet", pkt, prev[i] && prev[i]->buf->buffer == pkt->buf->buffer);
        if (!first[i] && !(first[i] = av_packet_clone(pkt))) return 1;
        if (!prev[i] && !(prev[i] = av_packet_alloc())) return 1;
        av_packet_unref(prev[i]);
        av_packet_move_ref(prev[i], pkt);
    }
    if (ret != AVERROR_EOF || av_read_frame(fmt, pkt) != AVERROR_EOF) return 1;
    avformat_close_input(&fmt);
    for (unsigned i = 0; i < tracks; i++) {
        if (first[i]) row("closed", first[i], 0);
        av_packet_free(&first[i]);
        av_packet_free(&prev[i]);
    }
    av_free(first);
    av_free(prev);
    av_packet_free(&pkt);
    return 0;
}
