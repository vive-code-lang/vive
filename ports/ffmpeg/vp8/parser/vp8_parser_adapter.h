/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_VP8_PARSER_LOCAL
#include VIVE_VP8_PARSER_LOCAL
#else
#include "vp8_parser_vive.h"
#endif

static int parse(AVCodecParserContext *s, AVCodecContext *avctx,
                 const uint8_t **out, int *out_size, const uint8_t *buf, int size)
{
    const struct vive_vp8_frame_fields_result frame = vive_vp8_frame_fields(buf, size);
    *out = buf;
    *out_size = size;
    if (frame.out_status == 0)
        return size;
    if (frame.out_status == 1) {
        av_log(avctx, AV_LOG_ERROR, "Invalid profile %u.\n", (unsigned)frame.out_profile);
        return size;
    }
    avctx->profile = frame.out_profile;
    s->key_frame = frame.out_key;
    s->pict_type = frame.out_key ? AV_PICTURE_TYPE_I : AV_PICTURE_TYPE_P;
    s->format = AV_PIX_FMT_YUV420P;
    s->field_order = AV_FIELD_PROGRESSIVE;
    s->picture_structure = AV_PICTURE_STRUCTURE_FRAME;
    if (frame.out_status == 3)
        av_log(avctx, AV_LOG_ERROR, "Invalid sync code %06x.\n", (unsigned)frame.out_sync);
    if (frame.out_status == 4) {
        s->width = frame.out_width;
        s->height = frame.out_height;
        s->coded_width = frame.out_coded_width;
        s->coded_height = frame.out_coded_height;
    }
    return size;
}
