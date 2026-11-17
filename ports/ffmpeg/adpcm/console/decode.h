/* SPDX-License-Identifier: LGPL-2.1-or-later */
enum ViveConsoleCodec {
    VIVE_ADPCM_PSX, VIVE_ADPCM_PSXC, VIVE_ADPCM_XA, VIVE_ADPCM_XMD,
    VIVE_ADPCM_AFC, VIVE_ADPCM_DTK, VIVE_ADPCM_THP, VIVE_ADPCM_THP_LE,
    VIVE_ADPCM_N64, VIVE_ADPCM_MTAF
};

static int vive_console_frame(AVCodecContext *avctx, AVFrame *frame,
                              int *got_frame, AVPacket *packet,
                              enum ViveConsoleCodec mode)
{
    ADPCMDecodeContext *ctx = avctx->priv_data;
    int channels = avctx->ch_layout.nb_channels;
    int has_extra = avctx->extradata != NULL;
    uint64_t allocated, samples, used, rounds, span;
    int ret;

    if (!vive_console_packet(packet->data, packet->size, mode, channels,
                             FFMAX(avctx->block_align, 0), has_extra, &allocated,
                             &samples, &used, &rounds, &span))
        return AVERROR_INVALIDDATA;
    frame->nb_samples = allocated;
    if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
        return ret;
    frame->nb_samples = samples;
    for (uint64_t round = 0; round < rounds; round++) {
        for (int ch = 0; ch < channels; ch++) {
            ADPCMChannelStatus *s = &ctx->status[ch];
            uint64_t last, older, valid;
            if (!vive_console_plane(packet->data, packet->size, avctx->extradata,
                                    avctx->extradata_size, frame->extended_data[ch],
                                    frame->linesize[0], mode, channels, ch, round,
                                    span, samples, has_extra, ctx->has_status,
                                    HAVE_BIGENDIAN, s->sample1, s->sample2,
                                    &last, &older, &valid))
                return AVERROR_INVALIDDATA;
            if (mode == VIVE_ADPCM_MTAF) {
                s->predictor = (int32_t)last;
                s->step = older;
            } else {
                s->sample1 = (int32_t)last;
                s->sample2 = (int32_t)older;
            }
            if (!valid)
                return AVERROR_INVALIDDATA;
        }
    }
    if ((mode == VIVE_ADPCM_THP || mode == VIVE_ADPCM_THP_LE) && !has_extra)
        ctx->has_status = 1;
    if (!used)
        return AVERROR_INVALIDDATA;
    *got_frame = 1;
    return used;
}

#define VIVE_CONSOLE_DECODER(name, id)                                  \
static int vive_##name##_frame(AVCodecContext *avctx, AVFrame *frame,   \
                               int *got_frame, AVPacket *packet)       \
{                                                                      \
    return vive_console_frame(avctx, frame, got_frame, packet, id);     \
}
VIVE_CONSOLE_DECODER(psx,  VIVE_ADPCM_PSX)
VIVE_CONSOLE_DECODER(psxc, VIVE_ADPCM_PSXC)
VIVE_CONSOLE_DECODER(xa,   VIVE_ADPCM_XA)
VIVE_CONSOLE_DECODER(xmd,  VIVE_ADPCM_XMD)
VIVE_CONSOLE_DECODER(afc,  VIVE_ADPCM_AFC)
VIVE_CONSOLE_DECODER(dtk,  VIVE_ADPCM_DTK)
VIVE_CONSOLE_DECODER(thp,  VIVE_ADPCM_THP)
VIVE_CONSOLE_DECODER(thp_le, VIVE_ADPCM_THP_LE)
VIVE_CONSOLE_DECODER(n64,  VIVE_ADPCM_N64)
VIVE_CONSOLE_DECODER(mtaf, VIVE_ADPCM_MTAF)
#undef VIVE_CONSOLE_DECODER
