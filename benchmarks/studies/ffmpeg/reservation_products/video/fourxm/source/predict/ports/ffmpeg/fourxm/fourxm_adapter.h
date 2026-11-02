/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef AVCODEC_FOURXM_ADAPTER_H
#define AVCODEC_FOURXM_ADAPTER_H

#include "fourxm_vive.h"

static int fourxm_predict_block(FourXContext *f, uint16_t *dst, const uint16_t *src,
                                int motion, int log2w, int rows, int stride,
                                int scale, unsigned dc)
{
    const size_t bytes = (size_t)stride * f->avctx->height * sizeof(*dst);
    if (!vive_fourxm_predict((const uint8_t *)f->last_frame_buffer, bytes,
                             (uint8_t *)f->frame_buffer, bytes,
                             src - f->last_frame_buffer, dst - f->frame_buffer,
                             (uint64_t)(int64_t)motion, log2w, rows, stride,
                             scale, dc, HAVE_BIGENDIAN)) {
        av_log(f->avctx, AV_LOG_ERROR, "mv out of pic\n");
        return AVERROR_INVALIDDATA;
    }
    return 0;
}

#endif
