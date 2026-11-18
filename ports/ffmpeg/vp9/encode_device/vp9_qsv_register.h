/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "vp9_encode_device.h"

static av_cold int qsv_enc_init(AVCodecContext *avctx)
{
    QSVVP9EncContext *encoder = avctx->priv_data;
    QSVEncContext *q = &encoder->qsv;
#define VP9_OFFSET(field) offsetof(mfxExtVP9Param, field)
    static const uint16_t layout[] = {
        VP9_OFFSET(Header.BufferId), VP9_OFFSET(Header.BufferSz), VP9_OFFSET(WriteIVFHeaders),
#if QSV_HAVE_EXT_VP9_TILES
        VP9_OFFSET(NumTileColumns), VP9_OFFSET(NumTileRows),
#endif
    };
#undef VP9_OFFSET
    uint64_t power;
    av_assert0(vive_vp9_qsv_setup((const uint8_t *)layout, sizeof(layout),
               (uint8_t *)&q->extvp9param, sizeof(q->extvp9param), MFX_EXTBUFF_VP9_PARAM,
               sizeof(q->extvp9param), MFX_CODINGOPTION_OFF, q->tile_cols, q->tile_rows, HAVE_BIGENDIAN, &power));
    q->low_power = power;
    return ff_qsv_enc_init(avctx, q);
}
