/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_loas.h"
#include "aac_parser_frame.h"

bool ff_vive_loas_progress(uint64_t job, uint64_t state, uint64_t count, uint64_t found)
{
    ViveParserFrame *f = (ViveParserFrame *)(uintptr_t)job;
    LATMParseContext *s = f->parser->priv_data;
    s->pc.state = state;
    s->count = (int32_t)count;
    s->pc.frame_start_found = found;
    return true;
}

static int latm_parse(AVCodecParserContext *parser, AVCodecContext *codec,
                      const uint8_t **out, int *out_size, const uint8_t *data, int size)
{
    LATMParseContext *s = parser->priv_data;
    ViveParserFrame frame = vive_parser_frame(parser, codec, data, size, out, out_size);
    uint64_t consumed = size;
    vive_loas_parse(data, size, (uintptr_t)&frame, parser->flags & PARSER_FLAG_COMPLETE_FRAMES,
                    s->pc.state, (uint32_t)s->count, s->pc.frame_start_found, (int64_t)END_NOT_FOUND,
                    &consumed);
    return (int)consumed;
}
