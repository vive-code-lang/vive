/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include <stdio.h>
#include "libavutil/mem.h"
#include "libavformat/av1dec.c"

typedef struct {
    const uint8_t *bytes;
    int size, pos, chunk, fault;
} Source;

static int fragment(void *opaque, uint8_t *dst, int request)
{
    Source *s = opaque;
    if (s->pos >= s->fault) return AVERROR(EIO);
    if (s->pos == s->size) return AVERROR_EOF;
    int n = FFMIN(FFMIN(request, s->chunk), FFMIN(s->size, s->fault)-s->pos);
    memcpy(dst, s->bytes+s->pos, n);
    s->pos += n;
    return n;
}

static int64_t seek_memory(void *opaque, int64_t delta, int whence)
{
    Source *s = opaque;
    if (whence == AVSEEK_SIZE) return s->size;
    int64_t pos = whence == SEEK_CUR ? s->pos+delta : whence == SEEK_END ? s->size+delta : delta;
    if (pos < 0 || pos > s->size) return AVERROR(EINVAL);
    return s->pos = pos;
}

static int history(const uint8_t *data, int length, const AVInputFormat *format,
                   int chunk, int short_input, int fault, int seekable)
{
    Source source = {data, short_input ? length/3 : length, 0, chunk, fault};
    AVFormatContext *s = avformat_alloc_context();
    AVPacket *pkt = av_packet_alloc();
    uint8_t *window = av_malloc(64);
    if (!s || !pkt || !window) return 1;
    AVIOContext *io = avio_alloc_context(window, 64, 0, &source, fragment, NULL, seekable ? seek_memory : NULL);
    if (!io) return 1;
    s->pb = io;
    s->flags |= AVFMT_FLAG_CUSTOM_IO;
    int ret = avformat_open_input(&s, NULL, format, NULL);
    printf("open %d %d %d %d %d\n", chunk, short_input, fault, seekable, ret);
    if (ret >= 0) {
        AV1DemuxContext *ctx = s->priv_data;
        const FFInputFormat *input = ffifmt(s->iformat);
        int failed = 0, number = 0;
        do {
            ret = input->read_packet(s, pkt);
            printf("packet %d %d %"PRId64" %u %u %"PRId64" %"PRId64" %d\n", number, ret, pkt->pos,
                   ctx->temporal_unit_size, ctx->frame_unit_size, ctx->pos, avio_tell(io), pkt->size);
            if (pkt->size) fwrite(pkt->data, 1, pkt->size, stdout);
            av_packet_unref(pkt);
            if (ret < 0) ++failed;
            if (number++ == 0 && seekable && format == &ff_obu_demuxer.p && avio_seek(io,0,SEEK_SET) >= 0)
                s->io_repositioned = 1;
        } while (failed < 2);
    }
    avformat_close_input(&s);
    av_freep(&io->buffer);
    avio_context_free(&io);
    av_packet_free(&pkt);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc != 3) return 1;
    const AVInputFormat *format = av_find_input_format(argv[1]);
    FILE *file = fopen(argv[2], "rb");
    if (!format || !file) return 1;
    fseek(file, 0, SEEK_END);
    int len = ftell(file);
    rewind(file);
    uint8_t *data = av_mallocz((size_t)len+AV_INPUT_BUFFER_PADDING_SIZE);
    if (!data || fread(data,1,len,file) != (size_t)len) return 1;
    fclose(file);
    av_log_set_level(AV_LOG_QUIET);
    const int chunks[] = {1,7,128};
    for (unsigned c=0; c<FF_ARRAY_ELEMS(chunks); ++c)
        for (int short_input=0; short_input<2; ++short_input)
            for (int err=0; err<3; ++err)
                for (int seekable=0; seekable<2; ++seekable)
                    if (history(data,len,format,chunks[c],short_input,err==0 ? INT_MAX : err==1 ? 3 : len/5,seekable)) return 1;
    av_free(data);
    return ferror(stdout) != 0;
}
