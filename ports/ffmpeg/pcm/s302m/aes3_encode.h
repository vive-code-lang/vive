/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "aes3_span.h"

static int s302m_encode_init(AVCodecContext *avctx)
{
    S302MEncContext *s = avctx->priv_data;
    uint64_t bits, rate;
    if (!vive_aes3_format(avctx->ch_layout.nb_channels, avctx->sample_fmt == AV_SAMPLE_FMT_S32,
                          (uint64_t)(int64_t)avctx->bits_per_raw_sample, &bits, &rate)) {
        av_log(avctx, AV_LOG_ERROR, "Encoding %d channel(s) is not allowed. Only 2, 4, 6 and 8 channels are supported.\n",
               avctx->ch_layout.nb_channels);
        return AVERROR(EINVAL);
    }
    if (avctx->sample_fmt == AV_SAMPLE_FMT_S32 && avctx->bits_per_raw_sample > 24)
        av_log(avctx, AV_LOG_WARNING, "encoding as 24 bits-per-sample\n");
    avctx->bits_per_raw_sample = bits;
    avctx->frame_size = 0;
    avctx->bit_rate = rate;
    s->framing_index = 0;
    return 0;
}

static int s302m_encode2_frame(AVCodecContext *avctx, AVPacket *pkt, const AVFrame *frame, int *got)
{
    S302MEncContext *s = avctx->priv_data;
    int channels = avctx->ch_layout.nb_channels, bits = avctx->bits_per_raw_sample;
    uint64_t size, written, next;
    *got = 0;
    if (!vive_aes3_packet_size(frame->nb_samples, channels, bits, &size)) {
        av_log(avctx, AV_LOG_ERROR, "number of samples in frame too big\n");
        return AVERROR(EINVAL);
    }
    size_t native = (size_t)frame->nb_samples * channels * av_get_bytes_per_sample(avctx->sample_fmt);
    if (!aes3_frame_span(frame, native))
        return AVERROR_INVALIDDATA;
    int err = ff_get_encode_buffer(avctx, pkt, size, 0);
    if (err < 0)
        return err;
    if (!vive_aes3_pack(frame->data[0], native, pkt->data, aes3_capacity(pkt->size, "encode"),
                        channels, bits, HAVE_BIGENDIAN, s->framing_index, &written, &next) || written != size) {
        av_packet_unref(pkt);
        return AVERROR_EXTERNAL;
    }
#ifdef VIVE_S302M_TESTS
    if (getenv("VIVE_AES3_TRACE"))
        fprintf(stderr, "VIVE_AES3 encode %d %" PRIu64 " %" PRIu64 "\n", s->framing_index, next, written);
#endif
    s->framing_index = next;
    *got = 1;
    return 0;
}
