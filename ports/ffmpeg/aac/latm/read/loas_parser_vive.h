/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_loas.h"

static int latm_parse(AVCodecParserContext *parser, AVCodecContext *codec,
                      const uint8_t **out, int *out_size, const uint8_t *data, int size)
{
    LATMParseContext *s = parser->priv_data;
    unsigned complete = parser->flags & PARSER_FLAG_COMPLETE_FRAMES;
    uint64_t next, state, count, found;
    *out = NULL;
    *out_size = 0;
    if (!vive_loas_plan(data, size, complete, s->pc.state, (uint32_t)s->count, s->pc.frame_start_found,
                        (int64_t)END_NOT_FOUND, &next, &state, &count, &found))
        return size;
    s->pc.state = state;
    s->count = (int32_t)count;
    s->pc.frame_start_found = found;
    if (!complete && ff_combine_frame(&s->pc, (int)next, &data, &size) < 0)
        return size;
    *out = data;
    *out_size = size;
    return (int)next;
}
