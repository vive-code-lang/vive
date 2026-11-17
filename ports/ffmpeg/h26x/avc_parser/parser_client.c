/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavcodec/avcodec.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

/* Exercise public parse2, including zero-byte consumption at an AU boundary.
 * A trace contains the observed packet bytes and the metadata after each call. */
static int parse(AVCodecParserContext *p, AVCodecContext *c,
                 const uint8_t *data, int size, int64_t pos)
{
    uint8_t *packet;
    int length;
    int64_t stamp = pos % 3 ? AV_NOPTS_VALUE : pos;
    int used = av_parser_parse2(p, c, &packet, &length, data, size, stamp, stamp, pos);
    const int64_t row[] = {
        pos, size, used, length, p->flags, p->frame_offset, p->next_frame_offset,
        p->pict_type, p->key_frame, p->repeat_pict, p->picture_structure, p->field_order,
        p->width, p->height, p->coded_width, p->coded_height, p->format, p->output_picture_number,
        p->dts_sync_point, p->dts_ref_dts_delta, p->pts_dts_delta, p->pts, p->dts,
        c->profile, c->level, c->framerate.num, c->framerate.den,
    };
    fwrite(row, sizeof(row), 1, stdout);
    if (length)
        fwrite(packet, 1, length, stdout);
    if (used < 0 || used > size || (size && !used && !length))
        exit(4);
    return used;
}

int main(int argc, char **argv)
{
    if (argc != 5)
        return 2;
    int chunk = atoi(argv[1]);
    AVCodecParserContext *p = av_parser_init(AV_CODEC_ID_H264);
    AVCodecContext *c = avcodec_alloc_context3(NULL);
    FILE *file = fopen(argv[3], "rb");
    FILE *extra = fopen(argv[4], "rb");
    if (chunk < 1 || !p || !c || !file || !extra)
        return 2;
    c->codec_id = AV_CODEC_ID_H264;
    c->codec_type = AVMEDIA_TYPE_VIDEO;
    c->pkt_timebase = (AVRational){1, 90000};
    p->flags |= atoi(argv[2]);
    fseek(extra, 0, SEEK_END);
    c->extradata_size = ftell(extra);
    rewind(extra);
    c->extradata = av_mallocz(c->extradata_size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!c->extradata || fread(c->extradata, 1, c->extradata_size, extra) != c->extradata_size)
        return 3;
    fclose(extra);
    av_log_set_level(AV_LOG_QUIET);

    uint8_t *buffer = av_malloc(chunk + AV_INPUT_BUFFER_PADDING_SIZE);
    int64_t pos = 0;
    size_t n;
    while ((n = fread(buffer, 1, chunk, file))) {
        memset(buffer + n, 0, AV_INPUT_BUFFER_PADDING_SIZE);
        int at = 0;
        while (at < n)
            at += parse(p, c, buffer + at, n - at, pos + at);
        pos += n;
    }
    parse(p, c, NULL, 0, pos);
    parse(p, c, NULL, 0, pos);
    av_free(buffer);
    av_parser_close(p);
    avcodec_free_context(&c);
    fclose(file);
    return ferror(stdout) ? 4 : 0;
}
