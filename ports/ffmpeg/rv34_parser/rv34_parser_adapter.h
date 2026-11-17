/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_RV34_PARSER_LOCAL
#include VIVE_RV34_PARSER_LOCAL
#else
#include "rv34_parser.h"
#endif

static int rv34_parse(AVCodecParserContext *s, AVCodecContext *avctx, const uint8_t **out,
                      int *out_size, const uint8_t *buf, int size)
{
    RV34ParseContext *pc = s->priv_data;
    uint64_t dts, stamp, time, type;
    av_assert0(vive_rv34_picture(buf, size, avctx->codec_id == AV_CODEC_ID_RV30,
                                 pc->key_dts, pc->key_pts, s->pts, s->pict_type,
                                 &dts, &stamp, &time, &type));
    pc->key_dts = dts;
    pc->key_pts = stamp;
    s->pts = time;
    s->pict_type = type;
    *out = buf;
    *out_size = size;
    return size;
}
