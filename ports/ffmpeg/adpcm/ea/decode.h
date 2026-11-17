/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int vive_ea_frame(AVCodecContext *avctx, AVFrame *frame,
                         int *got_frame, AVPacket *packet)
{
    ADPCMDecodeContext *ctx = avctx->priv_data;
    const int channels = avctx->ch_layout.nb_channels;
    uint64_t allocation, samples, consumed;
    int ret, mode;

    switch (avctx->codec_id) {
    case AV_CODEC_ID_ADPCM_EA:          mode = 0; break;
    case AV_CODEC_ID_ADPCM_EA_MAXIS_XA: mode = 1; break;
    case AV_CODEC_ID_ADPCM_EA_R1:       mode = 2; break;
    case AV_CODEC_ID_ADPCM_EA_R2:       mode = 3; break;
    case AV_CODEC_ID_ADPCM_EA_R3:       mode = 4; break;
    case AV_CODEC_ID_ADPCM_EA_XAS:      mode = 5; break;
    default: av_unreachable("unknown Electronic Arts ADPCM decoder");
    }
    if (!vive_ea_packet(packet->data, packet->size, mode, channels,
                        &allocation, &samples, &consumed)) {
        av_log(avctx, AV_LOG_ERROR, "invalid number of samples in packet\n");
        return AVERROR_INVALIDDATA;
    }
    frame->nb_samples = allocation;
    if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
        return ret;
    if (mode == 0 && samples != allocation)
        av_log(avctx, AV_LOG_WARNING, "mismatch in coded sample count\n");
    frame->nb_samples = samples;

    for (int lane = 0; lane < channels; lane++) {
        ADPCMChannelStatus *state = &ctx->status[lane];
        uint64_t last, older;
        if (mode < 2) {
            if (!vive_ea_packed(packet->data, packet->size, frame->extended_data[0],
                                samples * channels * 2, mode, channels, lane, HAVE_BIGENDIAN,
                                samples, (uint16_t)state->sample1, (uint16_t)state->sample2,
                                &last, &older))
                return AVERROR_INVALIDDATA;
            if (mode == 1) {
                state->sample1 = (int16_t)last;
                state->sample2 = (int16_t)older;
            }
        } else if (mode < 5) {
            if (!vive_ea_r_plane(packet->data, packet->size, frame->extended_data[lane],
                                 samples * 2, mode, channels, lane, HAVE_BIGENDIAN,
                                 samples, (uint16_t)state->predictor, (uint16_t)state->prev_sample,
                                 &last, &older))
                return AVERROR_INVALIDDATA;
            if (mode != 2) {
                state->predictor = (int16_t)last;
                state->prev_sample = (int16_t)older;
            }
        } else if (!vive_ea_xas_plane(packet->data, packet->size, frame->extended_data[lane],
                                      samples * 2, lane, HAVE_BIGENDIAN)) {
            return AVERROR_INVALIDDATA;
        }
    }
    *got_frame = 1;
    return consumed;
}
