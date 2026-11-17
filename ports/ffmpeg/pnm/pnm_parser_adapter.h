/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "pnm_adapter.h"

static int pnm_parse(AVCodecParserContext *s, AVCodecContext *avctx, const uint8_t **out,
                     int *out_size, const uint8_t *buf, int size)
{
    PNMParseContext *parse = s->priv_data;
    ParseContext *pc = &parse->pc;
    uint64_t next = END_NOT_FOUND, left = 0, resume = 0;
    if (pc->overread) {
        memmove(pc->buffer + pc->index, pc->buffer + pc->overread_index, pc->overread);
        pc->index += pc->overread;
        pc->overread_index += pc->overread;
        pc->overread = 0;
    }
    if (parse->remaining_bytes) {
        vive_netpbm_parse_remaining(parse->remaining_bytes, size, &left, &next);
    } else {
        int skip = 0;
        for (;;) {
            PNMContext frame;
            const uint8_t *start = pc->index ? pc->buffer : buf + skip;
            int length = pc->index ? pc->index : FFMAX(0, (int64_t)size - 2*(int64_t)skip);
            frame.bytestream = frame.bytestream_start = start;
            frame.bytestream_end = start + length;
            int ret = ff_pnm_decode_header(avctx, &frame);
            size_t used = frame.bytestream - start;
            if (ret >= 0) {
                int image = av_image_get_buffer_size(avctx->pix_fmt, avctx->width, avctx->height, 1);
                if (vive_netpbm_parse_boundary(start, length, used, frame.type + '0',
                                               frame.half, (int64_t)image, skip, pc->index,
                                               parse->ascii_scan, size, &next, &left, &resume))
                    parse->ascii_scan = resume;
                break;
            }
            if (used >= length)
                break;
            if (pc->index)
                pc->index = parse->ascii_scan = 0;
            else
                skip += FFMAX(used, 1);
        }
    }
    parse->remaining_bytes = left;
    if (ff_combine_frame(pc, (int)next, &buf, &size) < 0) {
        *out = NULL;
        *out_size = 0;
        return size;
    }
    *out = buf;
    *out_size = size;
    return (int)next;
}
