/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "parser_api.h"

static int ahx_parse(AVCodecParserContext *parser, AVCodecContext *codec, const uint8_t **out,
                     int *out_size, const uint8_t *data, int size)
{
    AHXParseContext *s = parser->priv_data;
    uint64_t state, header, length, boundary;
    *out = NULL;
    *out_size = 0;
    if (!vive_mpa_parse_ahx(data, size, s->pc.state, s->header, (uint32_t)s->size,
                            END_NOT_FOUND, &state, &header, &length, &boundary))
        return size;
    s->pc.state = state;
    s->header = header;
    s->size = (int32_t)length;
    int next = (int)boundary;
    if (ff_combine_frame(&s->pc, next, &data, &size) < 0)
        return size;
    parser->duration = 1152;
    parser->key_frame = 1;
    *out = data;
    *out_size = size;
    return next;
}
