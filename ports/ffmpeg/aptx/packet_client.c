/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavutil/common.h"
#include "libavutil/mem.h"

static int fail_stream, fail_grow, streams, grows;

AVStream *__real_avformat_new_stream(AVFormatContext *, const AVCodec *);
AVStream *__wrap_avformat_new_stream(AVFormatContext *s, const AVCodec *codec)
{
    AVStream *st;
    if (++streams == fail_stream)
        av_max_alloc(1);
    st = __real_avformat_new_stream(s, codec);
    if (streams == fail_stream)
        av_max_alloc(INT_MAX);
    fprintf(stderr, "stream allocation %d %d\n", streams, st != NULL);
    return st;
}

int __real_av_grow_packet(AVPacket *, int);
int __wrap_av_grow_packet(AVPacket *pkt, int size)
{
    int status;
    if (++grows == fail_grow)
        av_max_alloc(1);
    status = __real_av_grow_packet(pkt, size);
    if (grows == fail_grow)
        av_max_alloc(INT_MAX);
    fprintf(stderr, "packet allocation %d %d %d %d\n", grows, size, status, pkt->buf != NULL);
    return status;
}

typedef struct {
    FILE *fp;
    int left;
} Source;

static int read_bytes(void *opaque, uint8_t *dst, int size)
{
    Source *src = opaque;
    int n;
    if (!src->left)
        return AVERROR(EIO);
    n = fread(dst, 1, FFMIN(FFMIN(size, 29), src->left), src->fp);
    src->left -= n;
    return n ? n : AVERROR_EOF;
}

int main(int argc, char **argv)
{
    AVFormatContext *s = avformat_alloc_context();
    AVIOContext *io = NULL;
    AVPacket *pkt = av_packet_alloc(), *held = av_packet_alloc();
    AVDictionary *opts = NULL;
    uint8_t *saved = NULL;
    Source src = { 0 };
    int ret, count = 0, bad = 0;
    if (argc != 8)
        return 2;
    fail_stream = atoi(argv[4]);
    fail_grow = atoi(argv[5]);
    src.left = atoi(argv[6]);
    if (src.left >= 0) {
        src.fp = fopen(argv[2], "rb");
        if (!src.fp)
            return 2;
        io = avio_alloc_context(av_malloc(127), 127, 0, &src, read_bytes, NULL, NULL);
        s->pb = io;
        s->flags |= AVFMT_FLAG_CUSTOM_IO;
    }
    if (strcmp(argv[3], "-"))
        av_dict_set(&opts, "sample_rate", argv[3], 0);
    ret = avformat_open_input(&s, argv[2], av_find_input_format(argv[1]), &opts);
    fprintf(stderr, "open %d context %d options %d\n", ret, s != NULL, av_dict_count(opts));
    if (ret >= 0) {
        AVStream *st = s->streams[0];
        AVCodecParameters *p = st->codecpar;
        fprintf(stderr, "fields %d %d %d %d %d %d %d %"PRId64"\n",
                p->codec_id, p->codec_type, p->format, p->ch_layout.nb_channels,
                p->sample_rate, p->bits_per_coded_sample, p->block_align, st->start_time);
        while (count < atoi(argv[7])) {
            ret = av_read_frame(s, pkt);
            fprintf(stderr, "read %d %d %d %d %"PRId64" %"PRId64" %"PRId64"\n",
                    ret, pkt->size, pkt->flags, pkt->stream_index, pkt->pos, pkt->pts, pkt->duration);
            if (ret < 0)
                break;
            if (!count) {
                if (av_packet_ref(held, pkt) < 0)
                    return 2;
                saved = av_memdup(pkt->data, pkt->size);
            }
            fwrite(pkt->data, 1, pkt->size, stdout);
            fflush(stdout);
            av_packet_unref(pkt);
            count++;
        }
    }
    avformat_close_input(&s);
    if (saved) {
        bad = memcmp(saved, held->data, held->size) != 0;
        fprintf(stderr, "held after close %d %d %d\n", held->size,
                av_buffer_get_ref_count(held->buf), bad);
        fwrite(held->data, 1, held->size, stdout);
    }
    av_free(saved);
    av_packet_free(&held);
    av_packet_free(&pkt);
    av_dict_free(&opts);
    if (io)
        av_freep(&io->buffer);
    avio_context_free(&io);
    if (src.fp)
        fclose(src.fp);
    return bad;
}
