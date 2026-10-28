/* Exercise the original registered read_packet with a real, scripted AVIO. */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/packet.h"
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavformat/img2.h"
#include "libavformat/internal.h"
#include "libavutil/mem.h"

typedef struct {
    const char *name;
    int frame, bytes, start, eof, loop, terminal, seek_error, after_seek_error;
    int64_t extent;
    int count, number;
    int64_t pts;
    int first_empty;
} Case;

static const Case cases[] = {
    { "frame",       5, 8 },
    { "short",       5, 3 },
    { "whole",       0, 7, .extent = 7 },
    { "empty",       0, 0 },
    { "unknown",     0, 7, .extent = AVERROR(ENOSYS) },
    { "too-large",   0, 7, .extent = (int64_t)INT_MAX + 1 },
    { "allocation",  INT_MAX, 1 },
    { "read-error",  5, 0, .terminal = AVERROR(EIO) },
    { "read-eof",    5, 0 },
    { "initial-eof", 5, 0, .eof = 1 },
    { "refill",      5, 5, .eof = 1 },
    { "refill-late", 5, 5, .eof = 1, .first_empty = 1 },
    { "refill-after-failed-seek", 5, 5, .eof = 1, .loop = 1, .seek_error = AVERROR(ESPIPE), .first_empty = 1 },
    { "initial-loop",5, 5, .start = 5, .eof = 1, .loop = 1 },
    { "initial-fail",5, 5, .start = 5, .eof = 1, .loop = 1, .seek_error = AVERROR(ESPIPE) },
    { "retry",       5, 5, .start = 5, .loop = 1 },
    { "retry-fail",  5, 5, .start = 5, .loop = 1, .seek_error = AVERROR(ESPIPE) },
    { "twice-eof",   5, 0, .loop = 1 },
    { "retry-error", 5, 0, .loop = 1, .after_seek_error = AVERROR(EIO) },
    { "last-count",  5, 5, .count = INT_MAX - 1, .number = INT_MAX - 1, .pts = INT64_MAX - 1 },
    { "negative",    -1, 5, .extent = 5, .count = -2, .number = -1, .pts = -7 },
};
static const Case limits[] = {
    { "count-limit",  5, 5, .count = INT_MAX },
    { "number-limit", 5, 5, .number = INT_MAX },
    { "pts-limit",    5, 5, .pts = INT64_MAX },
};

typedef struct {
    const Case *c;
    int pos, seeks, reads, sizes;
} Input;

static int read_input(void *opaque, uint8_t *data, int size)
{
    Input *in = opaque;
    in->reads++;
    if (in->c->first_empty && in->reads == 1)
        return AVERROR_EOF;
    if (in->seeks && in->c->after_seek_error)
        return in->c->after_seek_error;
    if (in->pos == in->c->bytes)
        return in->c->terminal ? in->c->terminal : AVERROR_EOF;
    size = FFMIN(size, in->c->bytes - in->pos);
    for (int i = 0; i < size; i++)
        data[i] = (uint8_t)++in->pos;
    return size;
}

static int64_t seek_input(void *opaque, int64_t offset, int whence)
{
    Input *in = opaque;
    if (whence == AVSEEK_SIZE) {
        in->sizes++;
        return in->c->extent;
    }
    if (whence != SEEK_SET || offset != 0)
        return AVERROR(ESPIPE);
    in->seeks++;
    if (in->c->seek_error)
        return in->c->seek_error;
    return in->pos = 0;
}

static void capture(const char *name, const Case *c)
{
    Input in = { .c = c };
    AVFormatContext *ctx = avformat_alloc_context();
    AVIOContext *io = avio_alloc_context(av_malloc(32), 32, 0, &in, read_input, NULL, seek_input);
    AVPacket *pkt = av_packet_alloc();
    ctx->pb = io;
    ctx->flags |= AVFMT_FLAG_CUSTOM_IO | AVFMT_FLAG_NOPARSE | AVFMT_FLAG_NOFILLIN;
    const AVInputFormat *fmt = av_find_input_format(name);
    if (!fmt || ffifmt(fmt)->read_packet != ff_img_read_packet ||
        avformat_open_input(&ctx, NULL, fmt, NULL) < 0)
        exit(2);
    VideoDemuxData *s = ctx->priv_data;
    s->frame_size = c->frame;
    s->loop = c->loop;
    s->img_count = c->count;
    s->img_number = c->number;
    s->pts = c->pts;
    in = (Input){ .c = c, .pos = c->start };
    io->buf_ptr = io->buf_end = io->buffer;
    io->pos = c->start;
    io->direct = 1;
    io->error = 0;
    io->eof_reached = c->eof;
    int ret = ffifmt(ctx->iformat)->read_packet(ctx, pkt);
    unsigned padding = 0;
    if (!ret)
        for (int i = 0; i < AV_INPUT_BUFFER_PADDING_SIZE; i++)
            padding |= pkt->data[pkt->size + i];
    printf("%s %s %d %d %d %"PRId64" %d %d %d %d %d %"PRId64" %d %d %d %u ",
           name, c->name, ret, s->img_count, s->img_number, s->pts,
           in.pos, in.reads, in.sizes, in.seeks, ret ? 0 : pkt->size,
           ret ? 0 : pkt->pos, ret ? 0 : pkt->flags, ret ? 0 : pkt->stream_index,
           ffstream(ctx->streams[0])->need_parsing, padding);
    if (!ret)
        for (int i = 0; i < pkt->size; i++)
            printf("%02x", pkt->data[i]);
    printf(" %d\n", !!pkt->buf);
    av_packet_free(&pkt);
    avformat_close_input(&ctx);
    av_freep(&io->buffer);
    avio_context_free(&io);
}

static void suffix_scores(void)
{
    static const char *const names[] = {
        NULL, "", "pgmyuv", ".pgmyuv", "sample.pgmyuv", "sample.PgMyUv", "a.b.PGMYUV",
        "sample.pgmyuv.bin", "sample.pgmyuv.", "sample.pgmyuv?x", "sample.pgmyuVx", "sample.\xffgmyuv",
    };
    uint8_t bytes[8 + AVPROBE_PADDING_SIZE] = "P5\n8 8\n";
    const FFInputFormat *pgm = ffifmt(av_find_input_format("pgm_pipe"));
    const FFInputFormat *yuv = ffifmt(av_find_input_format("pgmyuv_pipe"));
    for (int i = 0; i < FF_ARRAY_ELEMS(names); i++) {
        AVProbeData p = { .filename = names[i], .buf = bytes, .buf_size = 7 };
        printf("%d %d %d\n", i, pgm->read_probe(&p), yuv->read_probe(&p));
    }
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "suffix")) {
        suffix_scores();
        return 0;
    }
    if (argc < 3)
        return 2;
    av_log_set_level(AV_LOG_QUIET);
    int bounded = !strcmp(argv[1], "limits");
    for (int i = 2; i < argc; i++) {
        const Case *suite = bounded ? limits : cases;
        int n = bounded ? FF_ARRAY_ELEMS(limits) : FF_ARRAY_ELEMS(cases);
        for (int j = 0; j < n; j++)
            capture(argv[i], suite + j);
    }
    return 0;
}
