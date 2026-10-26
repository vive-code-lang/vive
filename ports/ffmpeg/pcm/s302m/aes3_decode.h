/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "aes3_span.h"

static int s302m_decode_frame(AVCodecContext *avctx, AVFrame *frame, int *got, AVPacket *pkt)
{
    S302Context *s = avctx->priv_data;
    uint64_t channels, bits, samples, used, rate, written, action, kind;
    *got = 0;
    if (!vive_aes3_header(pkt->data, pkt->size, &channels, &bits, &samples, &used, &rate)) {
        av_log(avctx, AV_LOG_ERROR, pkt->size <= AES3_HEADER_LEN ? "frame is too short\n" : "frame has invalid header\n");
        return AVERROR_INVALIDDATA;
    }
    avctx->bits_per_raw_sample = bits;
    avctx->sample_fmt = bits == 16 ? AV_SAMPLE_FMT_S16 : AV_SAMPLE_FMT_S32;
    av_channel_layout_uninit(&avctx->ch_layout);
    switch (channels) {
    case 2: avctx->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_STEREO; break;
    case 4: avctx->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_QUAD; break;
    case 6: avctx->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_5POINT1_BACK; break;
    case 8: av_channel_layout_from_mask(&avctx->ch_layout, AV_CH_LAYOUT_5POINT1_BACK | AV_CH_LAYOUT_STEREO_DOWNMIX); break;
    }
    frame->nb_samples = samples;
    int err = ff_get_buffer(avctx, frame, 0);
    if (err < 0)
        return err;
    avctx->bit_rate = rate;
    size_t native = samples * channels * av_get_bytes_per_sample(avctx->sample_fmt);
    if (!aes3_frame_span(frame, native)) {
        av_frame_unref(frame);
        return AVERROR_INVALIDDATA;
    }
    if (!vive_aes3_unpack(pkt->data + AES3_HEADER_LEN, used, frame->data[0], aes3_capacity(native, "decode"),
                          channels, bits, HAVE_BIGENDIAN, s->non_pcm_mode, &written, &action, &kind) ||
        written != native) {
        av_frame_unref(frame);
        return AVERROR_EXTERNAL;
    }
#ifdef VIVE_S302M_TESTS
    if (getenv("VIVE_AES3_TRACE"))
        fprintf(stderr, "VIVE_AES3 decode %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", action, kind, written);
#endif
    if (action) {
        av_frame_unref(frame);
        if (action == 2) {
            av_log(avctx, AV_LOG_ERROR, "S302 non PCM mode with data type %" PRIu64 " not supported\n", kind);
            return AVERROR_PATCHWELCOME;
        }
        return pkt->size;
    }
    avctx->sample_rate = 48000;
    *got = 1;
    return pkt->size;
}
