/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "adx_surface.h"

#ifdef VIVE_ADX_DECODER
static int adx_decode_header(AVCodecContext *avctx, const uint8_t *buf,
                             int bufsize, int *header_size, int *coeff)
{
    uint64_t status, offset, channels, rate, bitrate, cutoff;
    if (!vive_adx_header(buf, bufsize, &status, &offset, &channels, &rate, &bitrate, &cutoff))
        return AVERROR_INVALIDDATA;
    if (status == 1) {
        avpriv_request_sample(avctx, "Support for this ADX format");
        return AVERROR_PATCHWELCOME;
    }
    if (avctx->ch_layout.nb_channels != channels) {
        av_channel_layout_uninit(&avctx->ch_layout);
        avctx->ch_layout.order = AV_CHANNEL_ORDER_UNSPEC;
        avctx->ch_layout.nb_channels = channels;
    }
    avctx->sample_rate = rate;
    if (status == 2)
        return AVERROR_INVALIDDATA;
    avctx->bit_rate = bitrate;
    if (coeff)
        ff_adx_calculate_coeffs(cutoff, rate, COEFF_BITS, coeff);
    *header_size = offset;
    return 0;
}

static int adx_decode_body(AVCodecContext *avctx, AVFrame *frame, int *got_frame,
                           const uint8_t *buf, int size, int packet_size)
{
    ADXContext *c = avctx->priv_data;
    uint64_t allocated, complete, blocks, eof;
    int ret;
    if (!vive_adx_packet(buf, size, c->channels, &allocated, &complete, &blocks, &eof))
        return AVERROR_INVALIDDATA;
    if (allocated) {
        frame->nb_samples = allocated;
        if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
            return ret;
        for (int ch = 0; ch < c->channels; ch++) {
            ADXChannelState *p = &c->prev[ch];
            uint64_t last, older;
            if (!vive_adx_decode_plane(buf, size, frame->extended_data[ch], allocated * 2,
                                       HAVE_BIGENDIAN, c->channels, ch, blocks, c->coeff[0],
                                       c->coeff[1], p->s1, p->s2, &last, &older))
                return AVERROR_INVALIDDATA;
            p->s1 = last;
            p->s2 = older;
        }
        frame->nb_samples = complete;
    }
    c->eof = eof;
    *got_frame = !!allocated;
    return packet_size;
}
#endif

#ifdef VIVE_ADX_ENCODER
static int adx_write_data(AVCodecContext *avctx, AVPacket *pkt, const int16_t *samples, int offset)
{
    ADXContext *c = avctx->priv_data;
    int channels = avctx->ch_layout.nb_channels;
    if (offset) {
        if (!vive_adx_write_header(pkt->data, pkt->size, channels, avctx->sample_rate, c->cutoff))
            return AVERROR_BUG;
        c->header_parsed = 1;
    }
    for (int ch = 0; ch < channels; ch++) {
        ADXChannelState *p = &c->prev[ch];
        uint64_t last, older;
        if (!vive_adx_encode_plane((const uint8_t *)samples, BLOCK_SAMPLES * channels * 2,
                                   pkt->data + offset, BLOCK_SIZE, HAVE_BIGENDIAN,
                                   channels, ch, c->coeff[0], c->coeff[1], p->s1, p->s2,
                                   &last, &older))
            return AVERROR_BUG;
        p->s1 = last;
        p->s2 = older;
        offset += BLOCK_SIZE;
    }
    return 0;
}
static av_cold int adx_encode_init(AVCodecContext *avctx)
{
    ADXContext *c = avctx->priv_data;
    uint64_t samples, cutoff;
    if (!vive_adx_encoder_setup(avctx->ch_layout.nb_channels, &samples, &cutoff)) {
        av_log(avctx, AV_LOG_ERROR, "Invalid number of channels\n");
        return AVERROR(EINVAL);
    }
    avctx->frame_size = samples;
    c->cutoff = cutoff;
    ff_adx_calculate_coeffs(cutoff, avctx->sample_rate, COEFF_BITS, c->coeff);
    return 0;
}

static int adx_encode_frame(AVCodecContext *avctx, AVPacket *pkt,
                            const AVFrame *frame, int *got_packet)
{
    ADXContext *c = avctx->priv_data;
    const int16_t *samples = frame ? (const int16_t *)frame->data[0] : NULL;
    uint64_t size, prefix;
    int ret;
    if (!vive_adx_encode_packet(!!samples, c->header_parsed, c->eof,
                                avctx->ch_layout.nb_channels, &size, &prefix))
        return AVERROR_BUG;
    if (!size)
        return 0;
    if ((ret = ff_get_encode_buffer(avctx, pkt, size, 0)) < 0)
        return ret;
    if (samples) {
        if ((ret = adx_write_data(avctx, pkt, samples, prefix)) < 0)
            return ret;
    } else {
        if (!vive_adx_write_eof(pkt->data, pkt->size))
            return AVERROR_BUG;
        c->eof = 1;
    }
    *got_packet = 1;
    return 0;
}

#endif
