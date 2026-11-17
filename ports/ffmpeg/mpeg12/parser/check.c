/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/log.h"

static int emit(AVCodecParserContext *p, AVCodecContext *c, const uint8_t *data,
                int length, int pos, int *produced)
{
    uint8_t *packet;
    int used = av_parser_parse2(p, c, &packet, produced, data, length,
                                3003LL * pos, 3003LL * pos - 9009, pos);
    int64_t row[] = {
        used, *produced, p->pts, p->dts, p->pos, p->offset, p->frame_offset, p->next_frame_offset,
        p->width, p->height, p->coded_width, p->coded_height, p->pict_type, p->picture_structure,
        p->repeat_pict, p->field_order, p->format, c->codec_id, c->has_b_frames, c->width, c->height,
        c->coded_width, c->coded_height, c->framerate.num, c->framerate.den, c->bit_rate, c->rc_max_rate,
    };
    fwrite(row, sizeof(row), 1, stdout);
    if (*produced)
        fwrite(packet, *produced, 1, stdout);
    return used;
}

static int walk(const uint8_t *stream, int size, int chunk, int complete, int preset)
{
    enum AVCodecID id = preset & 1 ? AV_CODEC_ID_MPEG2VIDEO : AV_CODEC_ID_MPEG1VIDEO;
    AVCodecParserContext *p = av_parser_init(id);
    AVCodecContext *c = avcodec_alloc_context3(NULL);
    if (!p || !c)
        return 1;
    c->codec_id = id;
    c->max_pixels = preset & 2 ? 100 : 1048576;
    if (preset & 4)
        c->width = c->coded_width = c->height = c->coded_height = 32;
    if (complete)
        p->flags |= PARSER_FLAG_COMPLETE_FRAMES;
    int pos = 0, produced;
    while (pos < size) {
        int left = size - pos;
        int used = emit(p, c, stream + pos, left < chunk ? left : chunk, pos, &produced);
        if (used < 0 || (!used && !produced))
            return 1;
        pos += used;
    }
    do {
        emit(p, c, NULL, 0, pos, &produced);
    } while (produced);
    av_parser_close(p);
    avcodec_free_context(&c);
    return 0;
}

int main(void)
{
    uint8_t stream[256 + AV_INPUT_BUFFER_PADDING_SIZE];
    av_log_set_level(AV_LOG_QUIET);
    for (int n = 0; n < 48; n++) {
        const uint8_t seq[] = { 0,0,1,0xb3, 0x10,0x00,0x70, n & 15, 0xff,0xff,0xe0 };
        const uint8_t ext[] = { 0,0,1,0xb5, 0x10, n & 15, n & 63, n * 3, 0, n * 7 };
        const uint8_t pic[] = { 0,0,1,0, 0x23, (n + 1) << 3, 0xff, 0xff };
        const uint8_t field[] = { 0,0,1,0xb5, 0x80,0xff, n & 3, n * 23, n * 19 };
        const uint8_t slice[] = { 0,0,1,1,0x88,0xff, 0,0,1,0x17,0x90 };
        const uint8_t end[] = { 0,0,1,0xb7 };
        uint8_t *tail = stream;
        memset(stream, 0, sizeof(stream));
#define APPEND(piece) do { memcpy(tail, piece, sizeof(piece)); tail += sizeof(piece); } while (0)
        APPEND(seq);
        if (n & 1) APPEND(ext);
        APPEND(pic);
        if (n & 2) APPEND(field);
        APPEND(slice);
        APPEND(pic); APPEND(field);
        if (n & 4) APPEND(field);
        APPEND(slice);
        if (n & 8) APPEND(end);
        APPEND(seq); APPEND(pic); APPEND(slice);
        if (n & 16) APPEND(end);
#undef APPEND
        int length = tail - stream - n % 5;
        const int chunks[] = { 1, 2, 3, 5, 13, 37, length };
        for (unsigned i = 0; i < sizeof(chunks)/sizeof(*chunks); i++)
            if (walk(stream, length, chunks[i], 0, n & 7))
                return 1;
        if (walk(stream, length, length, 1, n & 7))
            return 1;
    }
    return ferror(stdout);
}
