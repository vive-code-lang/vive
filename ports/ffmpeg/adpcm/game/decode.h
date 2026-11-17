/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int vive_game_audio_frame(AVCodecContext *avctx, AVFrame *frame,
                                 int *got_frame, AVPacket *packet)
{
    ADPCMDecodeContext *ctx = avctx->priv_data;
    int channels = avctx->ch_layout.nb_channels;
    int argo = avctx->codec_id == AV_CODEC_ID_ADPCM_ARGO;
    int mode = argo ? 0 : avctx->codec_id == AV_CODEC_ID_ADPCM_AGM ? 1 : 2;
    uint64_t count, used;
    int ret;

    if (!vive_game_audio_packet(packet->size, channels, mode, &count, &used))
        return AVERROR_INVALIDDATA;
    frame->nb_samples = count;
    if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
        return ret;
    for (int ch = 0; ch < channels; ch++) {
        ADPCMChannelStatus *state = &ctx->status[ch];
        int *first = argo ? &state->sample1 : &state->predictor;
        int *second = argo ? &state->sample2 : &state->step;
        uint64_t last, following;
        if (!vive_game_audio_plane(packet->data, used, frame->extended_data[argo ? ch : 0],
                                   frame->linesize[0], channels, ch, mode, HAVE_BIGENDIAN,
                                   count, *first, *second, &last, &following))
            return AVERROR_INVALIDDATA;
        *first = (int16_t)last;
        *second = (int16_t)following;
    }
    *got_frame = 1;
    return used;
}
