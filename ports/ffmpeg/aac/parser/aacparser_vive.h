/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aacparser.h"
#include "aac_parser_frame.h"

/* ff_parse_close releases the buffer in the leading ParseContext. */
typedef struct ViveAACParser {
    ParseContext pc;
    uint64_t window, remaining, frames;
} ViveAACParser;

bool ff_vive_aacp_progress(uint64_t job, uint64_t window, uint64_t remaining)
{
    ViveParserFrame *f = (ViveParserFrame *)(uintptr_t)job;
    ViveAACParser *s = f->parser->priv_data;
    s->window = window;
    s->remaining = remaining;
    return true;
}

bool ff_vive_aacp_key(uint64_t job, uint64_t key)
{
    ViveParserFrame *f = (ViveParserFrame *)(uintptr_t)job;
    f->parser->key_frame = (int)key;
    return true;
}

bool ff_vive_aacp_header(uint64_t job, uint64_t *header)
{
    ViveParserFrame *f = (ViveParserFrame *)(uintptr_t)job;
    *header = ((uint64_t)AV_RB24(f->data) << 32) | AV_RB32(f->data + 3);
    return true;
}

bool ff_vive_aacp_statistics(uint64_t job, uint64_t profile, uint64_t average, uint64_t frames)
{
    ViveParserFrame *f = (ViveParserFrame *)(uintptr_t)job;
    ViveAACParser *s = f->parser->priv_data;
    f->codec->profile = (int)profile;
    f->codec->bit_rate = (int64_t)average;
    s->frames = frames;
    return true;
}

static int vive_aac_parse(AVCodecParserContext *parser, AVCodecContext *codec,
                          const uint8_t **out, int *out_size, const uint8_t *data, int size)
{
    ViveAACParser *s = parser->priv_data;
    ViveParserFrame frame = vive_parser_frame(parser, codec, data, size, out, out_size);
    uint64_t consumed = size;
    vive_aacp_parse(data, size, (uintptr_t)&frame, parser->flags & PARSER_FLAG_COMPLETE_FRAMES,
                    s->window, s->remaining, s->pc.index, (int64_t)END_NOT_FOUND,
                    (int64_t)codec->profile, (int64_t)AV_PROFILE_UNKNOWN,
                    codec->bit_rate, s->frames, &consumed);
    return (int)consumed;
}
