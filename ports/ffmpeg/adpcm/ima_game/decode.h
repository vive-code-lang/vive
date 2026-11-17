/* SPDX-License-Identifier: LGPL-2.1-or-later */
enum ViveGameImaMethod {
    VIVE_GAME_IMA, VIVE_GAME_QT, VIVE_GAME_ALP, VIVE_GAME_SEAD, VIVE_GAME_OKI,
    VIVE_GAME_CUNNING, VIVE_GAME_MTF,
};
enum ViveGameImaHeader {
    VIVE_GAME_RAW, VIVE_GAME_ACORN, VIVE_GAME_EACS, VIVE_GAME_MAGIX,
    VIVE_GAME_MOFLEX, VIVE_GAME_PDA,
};

static int vive_game_ima_frame(AVCodecContext *avctx, AVFrame *frame, int *got_frame,
                               AVPacket *packet, int framing, int group, int low_first,
                               int method, int whole)
{
    ADPCMDecodeContext *ctx = avctx->priv_data;
    int channels = avctx->ch_layout.nb_channels;
    int planar = avctx->sample_fmt == AV_SAMPLE_FMT_S16P;
    uint64_t allocated, samples, header, count, used, histories[2], indices[2];
    int invalid_predictor = 0;
    int ret;

    if (!vive_game_ima_packet(packet->data, packet->size, channels, FFMAX(0, avctx->block_align),
                              framing, group, whole, &allocated, &samples, &header, &count, &used)) {
        if (framing == VIVE_GAME_MAGIX && channels == 1 && packet->size <= INT_MAX / 2)
            avpriv_request_sample(avctx, "mono ADPCM Magix");
        av_log(avctx, AV_LOG_ERROR, "invalid number of samples in packet\n");
        return AVERROR_INVALIDDATA;
    }
    frame->nb_samples = allocated;
    if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
        return ret;
    if (samples != allocated)
        av_log(avctx, AV_LOG_WARNING, "mismatch in coded sample count\n");
    frame->nb_samples = samples;
    if (!used) {
        av_log(avctx, AV_LOG_ERROR, "Nothing consumed\n");
        return AVERROR_INVALIDDATA;
    }

    if (header) {
        for (int ch = 0; ch < channels; ch++) {
            uint64_t error;
            if (!vive_game_ima_header(packet->data, packet->size, channels, ch, framing,
                                      &histories[ch], &indices[ch], &error))
                return AVERROR_INVALIDDATA;
            if (error == 1) {
                if (framing == VIVE_GAME_PDA)
                    av_log(avctx, AV_LOG_ERROR, "ERROR: step_index = %i\n", (int16_t)indices[ch]);
                else
                    av_log(avctx, AV_LOG_ERROR, "ERROR: step_index[%d] = %i\n", ch, (int16_t)indices[ch]);
                return AVERROR_INVALIDDATA;
            }
            invalid_predictor |= error == 2;
        }
        if (invalid_predictor)
            return AVERROR_INVALIDDATA;
    }
    for (int ch = 0; ch < channels; ch++) {
        ADPCMChannelStatus *s = &ctx->status[ch];
        uint64_t history = header ? histories[ch] : (uint64_t)s->predictor;
        uint64_t index = header ? indices[ch] : (uint64_t)s->step_index;
        uint8_t *dst = frame->extended_data[planar ? ch : 0];
        size_t bytes = samples * sizeof(int16_t) * (planar ? 1 : channels);
        if (!vive_game_ima_plane(packet->data, packet->size, dst, bytes,
                                 channels, ch, planar, group, low_first, method, HAVE_BIGENDIAN,
                                 header, count, history, index, &history, &index))
            return AVERROR_INVALIDDATA;
        s->predictor = (int)history;
        s->step_index = index;
    }
    *got_frame = 1;
    return used;
}

#define VIVE_GAME_FRAME(name, header, group, low_first, method, whole)                  \
static int vive_game_##name##_frame(AVCodecContext *avctx, AVFrame *frame,             \
                                    int *got_frame, AVPacket *packet)                   \
{                                                                                      \
    return vive_game_ima_frame(avctx, frame, got_frame, packet, VIVE_GAME_##header,     \
                               group, low_first, VIVE_GAME_##method, whole);            \
}
VIVE_GAME_FRAME(acorn,   ACORN,   1,   1, IMA,     0)
VIVE_GAME_FRAME(apc,     RAW,     1,   0, IMA,     0)
VIVE_GAME_FRAME(apm,     RAW,     2,   0, QT,      0)
VIVE_GAME_FRAME(cunning, RAW,     0,   1, CUNNING, 0)
VIVE_GAME_FRAME(ea_eacs, EACS,    1,   0, IMA,     0)
VIVE_GAME_FRAME(ea_sead, RAW,     1,   0, SEAD,    0)
VIVE_GAME_FRAME(escape,  RAW,     1,   0, ALP,     0)
VIVE_GAME_FRAME(magix,   MAGIX,   8,   1, IMA,     0)
VIVE_GAME_FRAME(moflex,  MOFLEX,  256, 1, IMA,     0)
VIVE_GAME_FRAME(mtf,     RAW,     2,   0, MTF,     0)
VIVE_GAME_FRAME(oki,     RAW,     1,   0, OKI,     0)
VIVE_GAME_FRAME(pda,     PDA,     1,   0, QT,      0)
VIVE_GAME_FRAME(ssi,     RAW,     1,   0, QT,      0)
VIVE_GAME_FRAME(alp,     RAW,     2,   0, ALP,     0)
VIVE_GAME_FRAME(ws,      RAW,     avctx->sample_fmt == AV_SAMPLE_FMT_S16P ? 0 : 2, 1, IMA, 1)
#undef VIVE_GAME_FRAME

static int vive_game_hvqm_frame(AVCodecContext *avctx, AVFrame *frame, int *got_frame, AVPacket *packet)
{
    ADPCMDecodeContext *ctx = avctx->priv_data;
    int channels = avctx->ch_layout.nb_channels;
    int version = avctx->codec_id == AV_CODEC_ID_ADPCM_IMA_HVQM2 ? 2 : 4;
    uint64_t samples, width;
    int ret;

    if (!vive_game_hvqm_packet(packet->data, packet->size, channels, version, &samples, &width)) {
        av_log(avctx, AV_LOG_ERROR, "invalid number of samples in packet\n");
        return AVERROR_INVALIDDATA;
    }
    frame->nb_samples = samples;
    if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
        return ret;
    size_t bytes = samples * channels * sizeof(int16_t);
    for (int ch = 0; ch < channels; ch++) {
        ADPCMChannelStatus *s = &ctx->status[ch];
        uint64_t history, index;
        if (!vive_game_hvqm_plane(packet->data, packet->size, frame->data[0], bytes, channels, ch,
                                  version, width, samples, HAVE_BIGENDIAN, s->predictor,
                                  s->step_index, &history, &index))
            return AVERROR_INVALIDDATA;
        s->predictor = (int)history;
        s->step_index = index;
    }
    *got_frame = 1;
    return packet->size;
}
