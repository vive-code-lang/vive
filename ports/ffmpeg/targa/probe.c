/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../testing/image_probe.h"

static const AVCodec *probe_codec(uint32_t mode)
{
    return mode == 2 ? avcodec_find_encoder(AV_CODEC_ID_TARGA) :
           avcodec_find_decoder(mode == 0 ? AV_CODEC_ID_TARGA : AV_CODEC_ID_TARGA_Y216);
}

static int probe_options(AVCodecContext *ctx, uint32_t mode, uint32_t flags)
{
    return av_opt_set_int(ctx->priv_data, "rle", !!(flags & 2), 0);
}

static enum AVPixelFormat probe_format(uint32_t bits)
{
    switch (bits) {
    case 8: return AV_PIX_FMT_PAL8;
    case 16: return AV_PIX_FMT_RGB555LE;
    case 24: return AV_PIX_FMT_BGR24;
    case 32: return AV_PIX_FMT_BGRA;
    case 40: return AV_PIX_FMT_GRAY8;
    default: die("unexpected input format"); return AV_PIX_FMT_NONE;
    }
}

