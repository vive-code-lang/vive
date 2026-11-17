/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_mp2_filter.h"
#include "encoder_api.h"

typedef struct MpegAudioContext {
    int is_fixed;
    uint64_t channels, frequency, lsf, bitrate, table, frame_bits, fraction, increment;
    uint64_t offset[2];
    uint8_t history[2][4096 * 2], subbands[2][36 * 32 * 4];
    uint8_t window[512 * 2], thresholds[64 * 4], gains[64 * 4];
} MpegAudioContext;

static av_cold int mpa_encode_init(AVCodecContext *avctx)
{
    MpegAudioContext *s = avctx->priv_data;
    uint64_t published;
    s->channels = avctx->ch_layout.nb_channels;
    avctx->frame_size = MPA_FRAME_SIZE;
    avctx->initial_padding = 512 - 32 + 1;
    if (!vive_mpa_encode_format(avctx->sample_rate, avctx->bit_rate, s->channels,
        &s->frequency, &s->lsf, &s->bitrate, &published, &s->table, &s->frame_bits, &s->increment)) {
        av_log(avctx, AV_LOG_ERROR, "bitrate %d is not allowed in mp2\n", (int)avctx->bit_rate / 1000);
        return AVERROR(EINVAL);
    }
    avctx->bit_rate = published;
    s->fraction = s->offset[0] = s->offset[1] = 0;
    return vive_mpa_encode_tables(s->window, sizeof(s->window), s->thresholds, sizeof(s->thresholds),
                                  s->gains, sizeof(s->gains), s->is_fixed, HAVE_BIGENDIAN) ? 0 : AVERROR_BUG;
}

static int mpa_encode_frame(AVCodecContext *avctx, AVPacket *packet, const AVFrame *frame, int *got)
{
    MpegAudioContext *s = avctx->priv_data;
    uint8_t scratch[384], factors[2 * 32 * 3], codes[2 * 32], tags[2 * 32], scores[2 * 32 * 2];
    uint64_t padding, bytes;
    for (unsigned ch = 0; ch < s->channels; ch++)
        if (!vive_mp2_filter_channel(frame->data[0], MPA_FRAME_SIZE * s->channels * 2,
            s->window, sizeof(s->window), s->history[ch], sizeof(s->history[ch]),
            s->subbands[ch], sizeof(s->subbands[ch]), scratch, sizeof(scratch), s->channels,
            ch, s->offset[ch], HAVE_BIGENDIAN, &s->offset[ch]))
            return AVERROR_BUG;
    if (!vive_mpa_encode_prepare((const uint8_t *)s->subbands, sizeof(s->subbands), s->thresholds,
        sizeof(s->thresholds), factors, sizeof(factors), codes, sizeof(codes), tags, sizeof(tags),
        scores, sizeof(scores), s->channels, s->table, s->frame_bits, s->fraction, s->increment,
        HAVE_BIGENDIAN, &s->fraction, &padding, &bytes))
        return AVERROR_BUG;

    int ret = ff_get_encode_buffer(avctx, packet, bytes, 0);
    if (ret < 0)
        return ret;
    if (!vive_mpa_encode_packet((const uint8_t *)s->subbands, sizeof(s->subbands), s->gains, sizeof(s->gains),
        factors, sizeof(factors), codes, sizeof(codes), tags, sizeof(tags), packet->data, bytes,
        s->channels, s->table, s->bitrate, s->frequency, s->lsf, padding, s->is_fixed, HAVE_BIGENDIAN))
        return AVERROR_BUG;
    if (frame->pts != AV_NOPTS_VALUE)
        packet->pts = frame->pts - ff_samples_to_time_base(avctx, avctx->initial_padding);
    *got = 1;
    return 0;
}
