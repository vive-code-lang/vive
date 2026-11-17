/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_JPEGLS_ENCODE_LOCAL
#include VIVE_JPEGLS_ENCODE_LOCAL
#else
#include "jls_packet_vive.h"
#include "jls_write.h"
#endif

static int jls_encode_packet(AVCodecContext *avctx, AVPacket *pkt, PutBitContext *bits,
                             const JLSState *state, int components)
{
    uint64_t count = (uint64_t)(bits->buf_ptr - bits->buf) * 8 + BUF_BITS - bits->bit_left;
    uint64_t capacity, used, emitted;
    int ret;

    if (!vive_jls_packet_capacity(count, components, AV_INPUT_BUFFER_PADDING_SIZE, &capacity))
        return AVERROR(ERANGE);
    av_assert0(vive_jls_write_finish(bits->buf_ptr, bits->buf_end - bits->buf_ptr, BUF_BITS,
                                     bits->bit_buf, bits->bit_left, &emitted));
    bits->buf_ptr += emitted;
    bits->bit_buf = 0;
    bits->bit_left = BUF_BITS;
    ret = ff_get_encode_buffer(avctx, pkt, capacity, 0);
    if (ret < 0)
        return ret;
    if (!vive_jls_packet_write(bits->buf, bits->buf_ptr - bits->buf, pkt->data, pkt->size,
                               count, avctx->width, avctx->height, components,
                               avctx->pix_fmt == AV_PIX_FMT_GRAY16 ? 16 : 8, state->near,
                               state->bpp, state->maxval, state->T1, state->T2,
                               state->T3, state->reset, &used))
        return AVERROR_INVALIDDATA;
    av_shrink_packet(pkt, used);
    return 0;
}
