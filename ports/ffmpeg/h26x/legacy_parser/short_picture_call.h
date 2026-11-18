/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_SHORT_PICTURE_CALL_H
#define FF_VIVE_SHORT_PICTURE_CALL_H
#include "vive_short_picture_parser.h"

typedef struct FFViveShortPicture {
    ParseContext *pc;
    const uint8_t *data;
    int size;
    const uint8_t **output;
    int *output_size;
} FFViveShortPicture;

static inline int ff_vive_parse_short_picture(AVCodecParserContext *s, const uint8_t **out, int *out_size,
                                              const uint8_t *data, int size, int h263)
{
    FFViveShortPicture call = { s->priv_data, data, size, out, out_size };
    uint64_t consumed;
    if (!vive_short_picture_parse(data, size, (uintptr_t)&call, call.pc->state, call.pc->frame_start_found,
                                  h263, !!(s->flags & PARSER_FLAG_COMPLETE_FRAMES), &consumed))
        return AVERROR_INVALIDDATA;
    return (int32_t)consumed;
}
#endif
