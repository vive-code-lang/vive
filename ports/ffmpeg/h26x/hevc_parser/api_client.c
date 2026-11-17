/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

#include "libavcodec/avcodec.h"
#include "libavcodec/hevc/ps.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

/* Each input record is an independent zero-padded demuxer buffer. The first
 * record contains extradata. Later zero-length records drain the parser. */
static int record(uint8_t **data)
{
    uint8_t header[4];
    size_t n = fread(header, 1, sizeof(header), stdin);
    if (!n && feof(stdin))
        return -1;
    if (n != sizeof(header))
        return -2;
    unsigned size = AV_RB32(header);
    if (size > INT_MAX)
        return -2;
    *data = av_mallocz((size_t)size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!*data || fread(*data, 1, size, stdin) != size) {
        av_freep(data);
        return -2;
    }
    return size;
}

static int parse(AVCodecParserContext *p, AVCodecContext *c, uint8_t *src,
                 int length, int64_t pos, int64_t timestamp, int *emitted)
{
    uint8_t *output;
    int used = av_parser_parse2(p, c, &output, emitted, src, length,
                                timestamp + 3, timestamp, pos);
    int64_t values[] = {
        length, used, *emitted, p->pict_type, p->repeat_pict, p->key_frame,
        p->picture_structure, p->field_order, p->output_picture_number,
        p->width, p->height, p->coded_width, p->coded_height, p->format,
        c->profile, c->level, c->framerate.num, c->framerate.den,
        p->pts, p->dts, p->frame_offset, p->next_frame_offset, p->cur_offset,
        p->pos, p->duration,
    };
    for (size_t i = 0; i < sizeof(values) / sizeof(*values); i++)
        printf("%" PRId64 "%c", values[i], i + 1 == sizeof(values) / sizeof(*values) ? '\n' : ' ');
    if (*emitted)
        fwrite(output, 1, *emitted, stdout);
    return used;
}

int main(int argc, char **argv)
{
    if (argc != 2)
        return 2;
    if (!strcmp(argv[1], "poc")) {
        unsigned bits;
        int previous, low, kind;
        while (scanf("%u%d%d%d", &bits, &previous, &low, &kind) == 4)
            printf("%d\n", ff_hevc_compute_poc2(bits, previous, low, kind));
        return ferror(stdin) || ferror(stdout);
    }
    AVCodecParserContext *parser = av_parser_init(AV_CODEC_ID_HEVC);
    AVCodecContext *codec = avcodec_alloc_context3(NULL);
    if (!parser || !codec)
        return 3;
    codec->codec_id = AV_CODEC_ID_HEVC;
    codec->extradata_size = record(&codec->extradata);
    if (codec->extradata_size < 0)
        return 2;
    if (!codec->extradata_size)
        av_freep(&codec->extradata);
    if (!strcmp(argv[1], "complete"))
        parser->flags |= PARSER_FLAG_COMPLETE_FRAMES;
    int size;
    int64_t pos = 0, timestamp = 0;
    uint8_t *data;
    while ((size = record(&data)) >= 0) {
        int at = 0;
        do {
            int emitted;
            int used = parse(parser, codec, size ? data + at : NULL, size - at,
                             pos + at, timestamp, &emitted);
            if (used < 0 || used > size - at || (size && !used && !emitted))
                return 4;
            at += used;
        } while (at < size);
        av_freep(&data);
        pos += size;
        timestamp += 9;
    }
    av_parser_close(parser);
    avcodec_free_context(&codec);
    return size != -1 || ferror(stdout);
}
