/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp8_frame.h"

static av_cold int vive_init(AVCodecContext *avctx)
{
    ViveDecoder *s = avctx->priv_data;
    s->video.refs = UINT32_MAX;
    return 0;
}

static void vive_flush(AVCodecContext *avctx)
{
    vive_vp8_frames_clear(avctx->priv_data);
}

static av_cold int vive_close(AVCodecContext *avctx)
{
    vive_flush(avctx);
    return 0;
}

static int vive_frame(AVCodecContext *avctx, AVFrame *out, int *got, AVPacket *pkt)
{
    return vive_vp8_frame(avctx->priv_data, avctx, out, got, pkt);
}

const FFCodec ff_vp8_vive_decoder = {
    .p.name         = "vp8_vive",
    CODEC_LONG_NAME("On2 VP8 (Vive)"),
    .p.type         = AVMEDIA_TYPE_VIDEO,
    .p.id           = AV_CODEC_ID_VP8,
    .p.capabilities = AV_CODEC_CAP_DR1,
    .p.wrapper_name = "vive",
    .priv_data_size = sizeof(ViveDecoder),
    .init           = vive_init,
    .close          = vive_close,
    .flush          = vive_flush,
    FF_CODEC_DECODE_CB(vive_frame),
};
