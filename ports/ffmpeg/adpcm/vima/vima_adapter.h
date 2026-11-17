/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_VIMA_LOCAL
#include VIVE_VIMA_LOCAL
#else
#include <vima_surface.h>
#endif

static av_cold int decode_init(AVCodecContext *avctx)
{
    avctx->sample_fmt = AV_SAMPLE_FMT_S16;
    return 0;
}

static int decode_frame(AVCodecContext *avctx, AVFrame *frame,
                        int *got_frame, AVPacket *pkt)
{
    const size_t padded = (size_t)pkt->size + AV_INPUT_BUFFER_PADDING_SIZE;
    uint64_t hints, samples, channels;
    int ret;

    if (!vive_vima_header(pkt->data, padded, pkt->size, &hints, &samples, &channels))
        return AVERROR_INVALIDDATA;
    av_channel_layout_uninit(&avctx->ch_layout);
    av_channel_layout_default(&avctx->ch_layout, channels);
    frame->nb_samples = samples;
    if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
        return ret;
    if (!vive_vima_decode(pkt->data, padded, frame->data[0], samples * channels * 2,
                          pkt->size, hints, samples, channels, HAVE_BIGENDIAN))
        return AVERROR_INVALIDDATA;
    *got_frame = 1;
    return pkt->size;
}
