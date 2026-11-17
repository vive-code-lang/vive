/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <adpcm/encoders/api.h>

enum ViveEncoderMode {
    VIVE_IMA_WAV, VIVE_IMA_QT, VIVE_IMA_AMV, VIVE_IMA_APM, VIVE_IMA_ALP,
    VIVE_IMA_SSI, VIVE_IMA_WS, VIVE_SWF, VIVE_MS, VIVE_YAMAHA, VIVE_ARGO
};

static const enum AVCodecID vive_encoder_ids[] = {
    AV_CODEC_ID_ADPCM_IMA_WAV, AV_CODEC_ID_ADPCM_IMA_QT, AV_CODEC_ID_ADPCM_IMA_AMV,
    AV_CODEC_ID_ADPCM_IMA_APM, AV_CODEC_ID_ADPCM_IMA_ALP, AV_CODEC_ID_ADPCM_IMA_SSI,
    AV_CODEC_ID_ADPCM_IMA_WS, AV_CODEC_ID_ADPCM_SWF, AV_CODEC_ID_ADPCM_MS,
    AV_CODEC_ID_ADPCM_YAMAHA, AV_CODEC_ID_ADPCM_ARGO
};

typedef struct ViveEncodedChannel {
    uint64_t first, second, step;
} ViveEncodedChannel;

typedef struct ADPCMEncodeContext {
    const AVClass *class;
    int block_size;
    enum ViveEncoderMode mode;
    ViveEncodedChannel channel[2];
    unsigned frontier;
    uint8_t *scratch;
} ADPCMEncodeContext;

static av_cold int vive_adpcm_encode_init(AVCodecContext *avctx)
{
    ADPCMEncodeContext *s = avctx->priv_data;
    uint64_t reason, frames, align, extra;
    for (s->mode = 0; vive_encoder_ids[s->mode] != avctx->codec_id; s->mode++)
        ;
    if (!vive_enc_layout(s->mode, avctx->ch_layout.nb_channels, s->block_size,
                         avctx->trellis, &reason, &frames, &align, &extra))
        return AVERROR(EINVAL);
    if (reason) {
        static const char *const message[] = {
            "", "block size must be power of 2", "invalid trellis size", "trellis not supported"
        };
        av_log(avctx, AV_LOG_ERROR, "%s\n", message[reason]);
        return reason == 3 ? AVERROR_PATCHWELCOME : AVERROR(EINVAL);
    }

    avctx->frame_size = frames;
    avctx->block_align = align;
    avctx->bits_per_coded_sample = av_get_bits_per_sample(avctx->codec_id);
    if (s->mode == VIVE_IMA_WAV || s->mode == VIVE_MS)
        avctx->bits_per_coded_sample = 4;
    if (extra) {
        avctx->extradata = av_mallocz(extra + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!avctx->extradata)
            return AVERROR(ENOMEM);
        avctx->extradata_size = extra;
        if (s->mode == VIVE_MS && !vive_enc_ms_extradata(avctx->extradata, extra, frames))
            return AVERROR_INVALIDDATA;
    }
    s->frontier = avctx->trellis ? 1U << avctx->trellis : 0;
    s->scratch = av_malloc(frames + s->frontier * (4 * 128 + 32) +
                           (s->frontier ? 65536 : 0));
    if (!s->scratch)
        return AVERROR(ENOMEM);
    for (int lane = 0; lane < avctx->ch_layout.nb_channels; lane++)
        s->channel[lane].first = s->channel[lane].second = 32768;
    return 0;
}

static av_cold int vive_adpcm_encode_close(AVCodecContext *avctx)
{
    ADPCMEncodeContext *s = avctx->priv_data;
    av_freep(&s->scratch);
    return 0;
}

static int vive_adpcm_encode_frame(AVCodecContext *avctx, AVPacket *pkt,
                                   const AVFrame *frame, int *got_packet)
{
    ADPCMEncodeContext *s = avctx->priv_data;
    const int channels = avctx->ch_layout.nb_channels;
    const int planar = av_sample_fmt_is_planar(avctx->sample_fmt);
    const size_t stride = sizeof(int16_t) * (planar ? 1 : channels);
    const size_t path_bytes = s->frontier * 128 * 4, node_bytes = s->frontier * 32;
    uint8_t *paths = s->scratch + avctx->frame_size, *nodes = paths + path_bytes;
    ViveEncodedChannel next[2];
    uint64_t bytes;
    int ret;
    if (!vive_enc_packet_span(s->mode, channels, frame->nb_samples, avctx->block_align, &bytes))
        return AVERROR_INVALIDDATA;
    if ((ret = ff_get_encode_buffer(avctx, pkt, bytes, 0)) < 0)
        return ret;
    /* Upstream accepts this combination at open and asserts on its first frame. */
    av_assert0(s->mode != VIVE_IMA_ALP || !s->frontier);
    for (int lane = 0; lane < channels; lane++) {
        const size_t skip = planar ? 0 : lane * sizeof(int16_t);
        const uint8_t *src = frame->extended_data[planar ? lane : 0] + skip;
        const size_t size = frame->nb_samples * stride - skip;
        if (!vive_enc_write_lane(src, size, pkt->data, bytes, s->scratch, avctx->frame_size,
                                 paths, path_bytes, nodes, node_bytes, nodes + node_bytes,
                                 s->frontier ? 65536 : 0, s->mode, lane, channels, frame->nb_samples,
                                 HAVE_BIGENDIAN, stride, s->frontier, s->channel[lane].first,
                                 s->channel[lane].second, s->channel[lane].step,
                                 &next[lane].first, &next[lane].second, &next[lane].step))
            return AVERROR_INVALIDDATA;
    }
    memcpy(s->channel, next, channels * sizeof(next[0]));
    *got_packet = 1;
    return 0;
}
