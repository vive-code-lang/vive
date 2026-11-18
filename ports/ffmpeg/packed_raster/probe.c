/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../testing/image_probe.h"

static const AVCodec *probe_codec(uint32_t mode)
{
    const enum AVCodecID ids[] = { AV_CODEC_ID_PTX, AV_CODEC_ID_ALIAS_PIX, AV_CODEC_ID_WBMP,
                                   AV_CODEC_ID_ALIAS_PIX, AV_CODEC_ID_WBMP };
    return mode < 3 ? avcodec_find_decoder(ids[mode]) : avcodec_find_encoder(ids[mode]);
}

static enum AVPixelFormat probe_format(uint32_t bits)
{
    return bits == 1 ? AV_PIX_FMT_MONOBLACK : bits == 8 ? AV_PIX_FMT_GRAY8 : AV_PIX_FMT_BGR24;
}

static int probe_options(AVCodecContext *ctx, uint32_t mode, uint32_t flags) { return 0; }
