/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aacparser.h"

/* The generic parser close function frees the buffer in this first member. */
typedef struct ViveAACParser {
    ParseContext pc;
    uint64_t window, remaining, frames;
} ViveAACParser;

static int vive_aac_parse(AVCodecParserContext *parser, AVCodecContext *codec,
                          const uint8_t **out, int *out_size, const uint8_t *data, int size)
{
    ViveAACParser *s = parser->priv_data;
    unsigned complete = parser->flags & PARSER_FLAG_COMPLETE_FRAMES;
    uint64_t next, found, accepted, profile, average;
    parser->key_frame = -1;
    *out = NULL;
    *out_size = 0;
    if (!vive_aacp_plan(data, size, complete, s->window, s->remaining, s->pc.index,
                        (int64_t)END_NOT_FOUND, &next, &s->window, &s->remaining, &found))
        return size;
    if (!complete && ff_combine_frame(&s->pc, (int)next, &data, &size) < 0) {
        vive_aacp_wait(s->remaining, size, &s->remaining);
        return size;
    }
    *out = data;
    *out_size = size;
    if (vive_aacp_info(data, size, found, (int64_t)codec->profile, (int64_t)AV_PROFILE_UNKNOWN,
                       codec->bit_rate, s->frames, &accepted, &profile, &average, &s->frames) && accepted) {
        parser->key_frame = 1;
        codec->profile = (int)profile;
        codec->bit_rate = (int64_t)average;
    }
    return (int)next;
}
