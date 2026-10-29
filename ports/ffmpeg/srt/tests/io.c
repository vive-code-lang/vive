/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

struct Writer { unsigned calls, refuse; };

static int put(void *opaque, const uint8_t *data, int size)
{
    struct Writer *w = opaque;
    fprintf(stderr, "write %u %d\n", ++w->calls, size);
    if (w->calls == w->refuse) return AVERROR(EIO);
    fwrite(data, 1, size, stdout);
    return size;
}

int main(int argc, char **argv)
{
    if (argc != 6) return 2;
    int direct = atoi(argv[1]), buffer_size = atoi(argv[2]), side_size = atoi(argv[3]), size = atoi(argv[4]);
    struct Writer state = { .refuse = (unsigned)atoi(argv[5]) };
    AVFormatContext *s = NULL;
    if (avformat_alloc_output_context2(&s, NULL, "srt", NULL) < 0) return 1;
    uint8_t *buf = av_malloc(buffer_size);
    s->pb = avio_alloc_context(buf, buffer_size, 1, &state, NULL, put, NULL);
    if (!s->pb) return 1;
    s->pb->direct = direct;
    s->flags |= AVFMT_FLAG_CUSTOM_IO;
    AVStream *st = avformat_new_stream(s, NULL);
    st->codecpar->codec_type = AVMEDIA_TYPE_SUBTITLE;
    st->codecpar->codec_id = AV_CODEC_ID_SUBRIP;
    if (avformat_write_header(s, NULL) < 0) return 1;
    AVPacket *p = av_packet_alloc();
    if (av_new_packet(p, size) < 0) return 1;
    memset(p->data, 'X', size);
    p->pts = p->dts = 10;
    p->duration = 2;
    if (side_size >= 0) {
        uint8_t *side = av_packet_new_side_data(p, AV_PKT_DATA_SUBTITLE_POSITION, side_size);
        if (!side) return 1;
        memset(side, 0, side_size);
        if (side_size == 16)
            for (int i = 0; i < 4; i++) AV_WL32(side + 4 * i, i + 1);
    }
    int frame = av_write_frame(s, p);
    int trailer = av_write_trailer(s);
    fprintf(stderr, "frame %d trailer %d io %d\n", frame, trailer, s->pb->error);
    av_packet_free(&p);
    av_freep(&s->pb->buffer);
    avio_context_free(&s->pb);
    avformat_free_context(s);
    return 0;
}
