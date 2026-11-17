/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CNG_ENCODE_ADAPTER_H
#define VIVE_CNG_ENCODE_ADAPTER_H
#include <stdbool.h>

bool vive_cng_encode(const uint8_t *input, size_t input_bytes,
                     uint8_t *expanded, size_t expanded_bytes,
                     uint8_t *refs, size_t ref_bytes,
                     uint8_t *window, size_t window_bytes,
                     uint8_t *work, size_t work_bytes,
                     uint8_t *packet, size_t packet_bytes,
                     uint64_t count, uint64_t blocksize, uint64_t order,
                     uint64_t big, uint64_t mode);

static int cng_encode_frame(AVCodecContext *avctx, AVPacket *avpkt,
                            const AVFrame *frame, int *got_packet_ptr)
{
    CNGContext *p = avctx->priv_data;
    int ret = ff_get_encode_buffer(avctx, avpkt, 1 + p->order, 0);
    if (ret) {
        av_log(avctx, AV_LOG_ERROR, "Error getting output packet\n");
        return ret;
    }
    if (!vive_cng_encode(frame->data[0], frame->nb_samples * sizeof(int16_t),
                         (uint8_t *)p->samples32, avctx->frame_size * sizeof(*p->samples32),
                         (uint8_t *)p->ref_coef, p->order * sizeof(*p->ref_coef),
                         (uint8_t *)p->lpc.windowed_samples, p->lpc.blocksize * sizeof(double),
                         (uint8_t *)p->lpc.lls_models, sizeof(p->lpc.lls_models),
                         avpkt->data, avpkt->size, frame->nb_samples, p->lpc.blocksize,
                         p->order, HAVE_BIGENDIAN, p->vive_arithmetic))
        return AVERROR_INVALIDDATA;
    *got_packet_ptr = 1;
    return 0;
}
#endif
