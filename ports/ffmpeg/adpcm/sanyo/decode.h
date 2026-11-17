/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int vive_sanyo_frame(AVCodecContext *avctx, AVFrame *frame, int *got_frame,
                            AVPacket *packet)
{
    ADPCMDecodeContext *ctx = avctx->priv_data;
    int channels = avctx->ch_layout.nb_channels;
    int width = avctx->bits_per_coded_sample;
    uint64_t samples, used;
    int ret;

    if (!vive_sanyo_packet(avctx->extradata, avctx->extradata ? avctx->extradata_size : 0,
                           packet->size, channels, width, &samples, &used))
        return AVERROR_INVALIDDATA;
    frame->nb_samples = samples;
    if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
        return ret;
    for (int ch = 0; ch < channels; ch++) {
        uint64_t last, step;
        if (!vive_sanyo_plane(packet->data, packet->size, frame->extended_data[ch],
                              samples * sizeof(int16_t), channels, ch, width, samples,
                              HAVE_BIGENDIAN, &last, &step))
            return AVERROR_INVALIDDATA;
        ctx->status[ch].predictor = (int16_t)last;
        ctx->status[ch].step = step;
    }
    *got_frame = 1;
    return used;
}
