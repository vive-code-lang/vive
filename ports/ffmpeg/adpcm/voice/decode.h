/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int vive_voice_frame(AVCodecContext *avctx, AVFrame *frame, int *got, AVPacket *packet)
{
    ADPCMDecodeContext *ctx = avctx->priv_data;
    const int channels = avctx->ch_layout.nb_channels;
    const int initial = !ctx->status[0].step_index;
    int kind, ret;
    uint64_t samples, used;

    switch (avctx->codec_id) {
    case AV_CODEC_ID_ADPCM_MS:      kind = 0; break;
    case AV_CODEC_ID_ADPCM_CT:      kind = 1; break;
    case AV_CODEC_ID_ADPCM_SBPRO_2: kind = 2; break;
    case AV_CODEC_ID_ADPCM_SBPRO_3: kind = 3; break;
    case AV_CODEC_ID_ADPCM_SBPRO_4: kind = 4; break;
    case AV_CODEC_ID_ADPCM_SWF:     kind = 5; break;
    case AV_CODEC_ID_ADPCM_ZORK:    kind = 6; break;
    default: av_unreachable("unregistered voice ADPCM codec");
    }
    if (!vive_voice_packet(packet->data, packet->size, kind, channels,
                           FFMAX(0, avctx->block_align), initial, &samples, &used))
        return AVERROR_INVALIDDATA;
    frame->nb_samples = samples;
    if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
        return ret;
    if (!used)
        return AVERROR_INVALIDDATA;

    for (int ch = 0; ch < channels; ch++) {
        ADPCMChannelStatus *s = &ctx->status[ch];
        uint8_t *dst = frame->extended_data[kind == 0 && channels > 2 ? ch : 0];
        size_t bytes = frame->linesize[0];
        uint64_t last, step;
        bool ok;
        switch (kind) {
        case 0:
            /* The stock MS reader can finish its final header in the AVPacket
             * zero padding when the partial block reports a single sample. */
            ok = vive_voice_ms_plane(packet->data, FFMAX((size_t)packet->size, 7U * channels),
                                     dst, bytes, channels, ch, samples, HAVE_BIGENDIAN, &last);
            break;
        case 1:
            ok = vive_voice_ct_plane(packet->data, used, dst, bytes, channels, ch, HAVE_BIGENDIAN,
                                     (uint16_t)s->predictor, s->step, &last, &step);
            if (ok) {
                s->predictor = (int16_t)last;
                s->step = step;
            }
            break;
        case 2:
        case 3:
        case 4:
            ok = vive_voice_sb_stream(packet->data, used, dst, bytes, kind, channels, ch, initial,
                                      HAVE_BIGENDIAN, (uint16_t)s->predictor, s->step, &last, &step);
            if (ok) {
                s->predictor = (int16_t)last;
                s->step = step;
            }
            break;
        case 5:
            ok = vive_voice_swf_plane(packet->data, used, dst, bytes, channels, ch,
                                      samples, HAVE_BIGENDIAN, &last);
            break;
        default:
            ok = vive_voice_zork_plane(packet->data, used, dst, bytes, channels, ch, HAVE_BIGENDIAN,
                                       (uint16_t)s->predictor, s->step_index, &last, &step);
            if (ok) {
                s->predictor = (int16_t)last;
                s->step_index = step;
            }
            break;
        }
        if (!ok)
            return AVERROR_INVALIDDATA;
    }
    if (kind >= 2 && kind <= 4)
        ctx->status[0].step_index = 1;
    *got = 1;
    return used;
}
