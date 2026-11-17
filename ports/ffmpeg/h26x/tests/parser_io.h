/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TEST_PARSER_IO_H
#define VIVE_TEST_PARSER_IO_H
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

/* Each length-prefixed record is one independently padded demuxer input.
 * Record zero supplies codec extradata, and an empty subsequent record drains. */
static int record(uint8_t **data)
{
    uint8_t header[4];
    if (fread(header, 1, sizeof(header), stdin) != sizeof(header))
        return -1;
    unsigned size = AV_RB32(header);
    *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!*data || fread(*data, 1, size, stdin) != size)
        return -2;
    return size;
}

static int public_parser(enum AVCodecID codec, int complete)
{
    AVCodecParserContext *p = av_parser_init(codec);
    AVCodecContext *c = avcodec_alloc_context3(NULL);
    if (!p || !c)
        return 1;
    c->codec_id = codec;
    c->extradata_size = record(&c->extradata);
    if (c->extradata_size < 0)
        return 1;
    if (complete)
        p->flags |= PARSER_FLAG_COMPLETE_FRAMES;
    uint8_t *data;
    int size, pos = 0;
    while ((size = record(&data)) >= 0) {
        int at = 0;
        do {
            uint8_t *out;
            int written;
            int used = av_parser_parse2(p, c, &out, &written, size ? data + at : NULL,
                                        size - at, pos, pos, pos);
            printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
                   size - at, used, written, p->key_frame, p->pict_type, p->picture_structure,
                   p->format, p->width, p->height, p->coded_width, p->coded_height, c->profile,
                   c->level, c->framerate.num, c->framerate.den, c->colorspace, c->color_range,
                   c->color_primaries, c->color_trc);
            if (written)
                fwrite(out, 1, written, stdout);
            if (used < 0 || used > size - at || (size && !used && !written))
                return 1;
            at += used;
            pos += used;
        } while (at < size);
        av_free(data);
    }
    av_parser_close(p);
    avcodec_free_context(&c);
    return size != -1 || ferror(stdout);
}

#endif
