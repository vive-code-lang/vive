/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include "pnm_adapter.h"

int ff_pnm_decode_header(AVCodecContext *avctx, PNMContext *s)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_MONOWHITE, AV_PIX_FMT_MONOBLACK, AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY16,
        AV_PIX_FMT_GRAY8A, AV_PIX_FMT_YA16, AV_PIX_FMT_RGB24, AV_PIX_FMT_RGB48,
        AV_PIX_FMT_RGBA, AV_PIX_FMT_RGBA64, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV420P9,
        AV_PIX_FMT_YUV420P10, AV_PIX_FMT_YUV420P16, AV_PIX_FMT_GRAYF32, AV_PIX_FMT_GBRPF32,
    };
    const uint8_t *start = s->bytestream;
    uint64_t state, used, magic, w, coded, h, format, limit, scale_at, scale_size, invalid;
    if (!vive_netpbm_header(start, s->bytestream_end - start, avctx->codec_id == AV_CODEC_ID_PGMYUV, LONG_MAX,
                            &state, &used, &magic, &w, &coded, &h, &format, &limit, &scale_at,
                            &scale_size, &invalid))
        return AVERROR_INVALIDDATA;
    s->bytestream += used;
    if (state & 1) {
        avctx->pix_fmt = formats[format];
        s->type = (int)magic - '0';
        s->half = magic == 'H' || magic == 'h';
        if (format >= 10 && format < 14)
            avctx->color_range = AVCOL_RANGE_MPEG;
    }
    if (state & 2) {
        if (av_image_check_size(w, coded, 0, avctx))
            return AVERROR_INVALIDDATA;
        int ret = ff_set_dimensions(avctx, w, coded);
        if (ret < 0)
            return ret;
    }
    if (state & 4) {
        if (magic > '7') {
            char text[32];
            memcpy(text, start + scale_at, scale_size);
            text[scale_size] = 0;
            if (av_sscanf(text, "%f", &s->scale) != 1 || !isfinite(s->scale) || s->scale == 0.f) {
                av_log(avctx, AV_LOG_ERROR, "Invalid scale.\n");
                return AVERROR_INVALIDDATA;
            }
            s->endian = s->scale < 0.f;
            s->scale = fabsf(s->scale);
        }
        if (state & 16)
            av_log(avctx, AV_LOG_ERROR, "Invalid maxval: %d\n", (int)invalid);
        s->maxval = limit;
    }
    if (!(state & 8))
        return AVERROR_INVALIDDATA;
    if (format >= 10 && format < 14)
        avctx->height = h;
    return 0;
}
