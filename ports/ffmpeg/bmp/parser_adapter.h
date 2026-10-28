/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "bmp_adapter.h"

static int bmp_parse(AVCodecParserContext *s, AVCodecContext *avctx,
                     const uint8_t **out, int *out_size, const uint8_t *buf, int buf_size)
{
    BMPParseContext *bpc = s->priv_data;
    uint64_t state, before_join, after_join, file_size, remaining, boundary;
    int next;

    *out = NULL;
    *out_size = 0;
    if (!vive_bmp_parse_frame(buf, buf_size, bpc->pc.index, bpc->pc.state64,
                              bpc->pc.frame_start_found, bpc->fsize, bpc->remaining_size,
                              &state, &before_join, &after_join, &file_size, &remaining, &boundary))
        return buf_size;
    bpc->pc.state64 = state;
    bpc->pc.frame_start_found = before_join;
    bpc->fsize = file_size;
    bpc->remaining_size = remaining;
    next = (int64_t)boundary;
    if (ff_combine_frame(&bpc->pc, next, &buf, &buf_size) < 0)
        return buf_size;
    bpc->pc.frame_start_found = after_join;
    *out = buf;
    *out_size = buf_size;
    return next;
}
