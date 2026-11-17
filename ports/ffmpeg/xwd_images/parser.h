/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "xwd_vive.h"

static int xwd_parse(AVCodecParserContext *s, AVCodecContext *avctx,
                     const uint8_t **out, int *out_size, const uint8_t *buf, int size)
{
    XWDParseContext *p = s->priv_data;
    int next = size;
    s->pict_type = AV_PICTURE_TYPE_NONE;
    *out = NULL;
    *out_size = 0;
    if (!(s->flags & PARSER_FLAG_COMPLETE_FRAMES)) {
        uint64_t count, origin, left, found, boundary;
        if (!vive_xwd_scan(buf, size, p->hdr, sizeof(p->hdr), p->idx, p->origin,
                           (uint32_t)p->left, (int64_t)END_NOT_FOUND,
                           &count, &origin, &left, &found, &boundary))
            return size;
        p->idx = count;
        p->origin = origin;
        p->left = (int32_t)left;
        p->pc.frame_start_found |= found;
        next = (int)(int64_t)boundary;
        if (ff_combine_frame(&p->pc, next, &buf, &size) < 0)
            return size;
    }
    *out = buf;
    *out_size = size;
    s->pict_type = AV_PICTURE_TYPE_I;
    s->key_frame = 1;
    s->duration = 1;
    return next;
}
