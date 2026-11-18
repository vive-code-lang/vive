/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavutil/mem.h"

typedef struct CoeffInput {
    FILE *file;
    int armed;
} CoeffInput;

static int read_header_word(void *opaque, uint8_t *buf, int size)
{
    CoeffInput *input = opaque;
    /* Reading GENH's coefficient offsets follows successful stream creation. */
    if (ftell(input->file) >= 32 && !input->armed) {
        av_max_alloc(64);
        input->armed = 1;
    }
    size_t n = fread(buf, 1, FFMIN(4, size), input->file);
    return n ? (int)n : AVERROR_EOF;
}

int main(int argc, char **argv)
{
    if (argc != 2)
        return 1;
    CoeffInput input = { .file = fopen(argv[1], "rb") };
    const AVInputFormat *format = av_find_input_format("genh");
    const FFInputFormat *demux = ffifmt(format);
    AVFormatContext *s = avformat_alloc_context();
    AVIOContext *io = avio_alloc_context(av_malloc(32), 32, 0, &input, read_header_word, NULL, NULL);
    s->pb = io;
    s->iformat = format;
    s->priv_data = av_mallocz(demux->priv_data_size);
    int result = demux->read_header(s);
    av_max_alloc(INT_MAX);
    int ok = input.armed && s->nb_streams == 1 && result == AVERROR(ENOMEM);
    printf("streams %u coefficient allocation %d\n", s->nb_streams, result);
    s->pb = NULL;
    avformat_free_context(s);
    av_freep(&io->buffer);
    avio_context_free(&io);
    fclose(input.file);
    return !ok;
}
