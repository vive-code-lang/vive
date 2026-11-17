/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include "libavcodec/avcodec.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

typedef struct Input {
    const uint8_t *data;
    int size, cursor, stride, broken;
} Input;

static int read_input(void *opaque, uint8_t *buf, int n)
{
    Input *in = opaque;
    n = FFMIN(n, FFMIN(in->stride, in->size - in->cursor));
    if (n <= 0)
        return in->broken ? AVERROR(EIO) : AVERROR_EOF;
    memcpy(buf, in->data + in->cursor, n);
    in->cursor += n;
    return n;
}

static int64_t seek_input(void *opaque, int64_t pos, int whence)
{
    Input *in = opaque;
    if (whence == AVSEEK_SIZE)
        return in->size;
    if (whence == SEEK_CUR)
        pos += in->cursor;
    if (whence == SEEK_END)
        pos += in->size;
    if (pos < 0 || pos > in->size)
        return AVERROR(EINVAL);
    return in->cursor = pos;
}

static int run(uint8_t *data, int size, unsigned flags, unsigned stride, unsigned steps, unsigned max_alloc)
{
    const FFInputFormat *evc = ffifmt(av_find_input_format("evc"));
    AVProbeData probe = { .buf = data, .buf_size = size, .filename = "" };
    Input input = { data, size, 0, stride, flags & 2 };
    AVFormatContext *fmt = avformat_alloc_context();
    AVPacket *pkt = av_packet_alloc();
    AVIOContext *io = avio_alloc_context(av_malloc(71), 71, 0, &input, read_input, NULL,
                                          flags & 1 ? seek_input : NULL);
    int ret;
    if (!evc || !fmt || !pkt || !io)
        return 2;
    fmt->iformat = &evc->p;
    fmt->priv_data = av_mallocz(evc->priv_data_size);
    if (!fmt->priv_data)
        return 2;
    *(const AVClass **)fmt->priv_data = evc->p.priv_class;
    av_opt_set_defaults(fmt->priv_data);
    av_opt_set(fmt->priv_data, "framerate", "30000/1001", 0);
    fmt->pb = io;
    printf("probe %d\n", evc->read_probe(&probe));
    if (max_alloc)
        av_max_alloc(max_alloc);
    ret = evc->read_header(fmt);
    av_max_alloc(INT_MAX);
    printf("header %d %u\n", ret, fmt->nb_streams);
    if (fmt->nb_streams) {
        AVStream *st = fmt->streams[0];
        printf("stream %d %d %d %d/%d %d/%d %d\n", st->codecpar->codec_id, st->codecpar->codec_type,
               ffstream(st)->need_parsing, st->avg_frame_rate.num, st->avg_frame_rate.den,
               st->time_base.num, st->time_base.den, st->pts_wrap_bits);
    }
    for (unsigned i = 0; ret >= 0 && i < steps; i++) {
        ret = evc->read_packet(fmt, pkt);
        printf("packet %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d %d\n",
               ret, pkt->size, pkt->pos, pkt->pts, pkt->dts, avio_tell(io), io->error, io->eof_reached);
        if (pkt->size > 0)
            fwrite(pkt->data, 1, pkt->size, stdout);
        av_packet_unref(pkt);
    }
    printf("close %d\n", evc->read_close(fmt));
    av_packet_free(&pkt);
    av_freep(&io->buffer);
    avio_context_free(&io);
    avformat_free_context(fmt);
    return 0;
}

int main(void)
{
    uint8_t head[12];
    while (fread(head, 1, sizeof(head), stdin) == sizeof(head)) {
        int size = AV_RB32(head);
        uint8_t *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!data || fread(data, 1, size, stdin) != size)
            return 2;
        int ret = run(data, size, head[4], head[5], AV_RB16(head + 6), AV_RB32(head + 8));
        av_free(data);
        if (ret)
            return ret;
    }
    return ferror(stdin) || ferror(stdout);
}
