/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg ProRes RAW parser, Copyright (c) 2025 Lynne <dev@lynne.ee>. */
#ifdef VIVE_PRORES_RAW_PARSER_LOCAL
#include VIVE_PRORES_RAW_PARSER_LOCAL
#else
#include "prores_raw_parser_vive.h"
#endif

static int prores_raw_parse(AVCodecParserContext *s, AVCodecContext *avctx,
                            const uint8_t **poutbuf, int *poutbuf_size,
                            const uint8_t *buf, int buf_size)
{
    const struct vive_prores_raw_frame_fields_result frame =
        vive_prores_raw_frame_fields(buf, buf_size, avctx->codec_tag);
    static const int profiles[] = { AV_PROFILE_UNKNOWN, AV_PROFILE_PRORES_RAW, AV_PROFILE_PRORES_RAW_HQ };
    static const enum AVColorTransferCharacteristic transfers[] = {
        AVCOL_TRC_UNSPECIFIED, AVCOL_TRC_V_LOG, AVCOL_TRC_LINEAR
    };
    static const enum AVColorPrimaries primaries[] = {
        AVCOL_PRI_UNSPECIFIED, AVCOL_PRI_V_GAMUT, AVCOL_PRI_UNSPECIFIED
    };

    if (frame.out_profile)
        avctx->profile = profiles[frame.out_profile];
    switch (frame.out_status) {
    case 1:
        avpriv_request_sample(avctx, "Profile %d", (int)frame.out_detail);
        break;
    case 2:
        avpriv_request_sample(avctx, "Version %d", (int)frame.out_detail);
        break;
    case 3:
        if (frame.out_color)
            avctx->color_primaries = primaries[frame.out_color];
        avctx->color_trc = transfers[frame.out_color];
        s->width = frame.out_width;
        s->height = frame.out_height;
        s->coded_width = frame.out_coded_width;
        s->coded_height = frame.out_coded_height;
        s->format = AV_PIX_FMT_BAYER_RGGB16;
        s->key_frame = 1;
        s->pict_type = AV_PICTURE_TYPE_I;
        s->field_order = AV_FIELD_PROGRESSIVE;
        s->picture_structure = AV_PICTURE_STRUCTURE_FRAME;
        *poutbuf = buf;
        *poutbuf_size = buf_size;
        break;
    }
    return buf_size;
}
