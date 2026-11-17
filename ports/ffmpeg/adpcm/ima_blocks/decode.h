/* SPDX-License-Identifier: LGPL-2.1-or-later */
enum ViveIMABlock {
    VIVE_IMA_WAV, VIVE_IMA_XBOX, VIVE_IMA_QT, VIVE_IMA_DK3, VIVE_IMA_DK4,
    VIVE_IMA_DAT4, VIVE_IMA_RAD, VIVE_IMA_SMJPEG, VIVE_IMA_ISS, VIVE_IMA_AMV,
    VIVE_IMA_4XM
};

static int vive_ima_block_frame(AVCodecContext *avctx, AVFrame *frame, int *got,
                                AVPacket *packet, enum ViveIMABlock kind)
{
    ADPCMDecodeContext *c = avctx->priv_data;
    int channels = avctx->ch_layout.nb_channels;
    int planar = avctx->sample_fmt == AV_SAMPLE_FMT_S16P;
    uint64_t count, published, used;
    if (!vive_ima_block_packet(packet->data, packet->size, kind, avctx->bits_per_coded_sample,
                               channels, FFMAX(0, avctx->block_align), &count, &published, &used)) {
        av_log(avctx, AV_LOG_ERROR, "invalid number of samples in packet\n");
        return AVERROR_INVALIDDATA;
    }
    frame->nb_samples = count;
    int ret = ff_get_buffer(avctx, frame, 0);
    if (ret < 0)
        return ret;

    if (kind == VIVE_IMA_DK3) {
        size_t words = count * channels;
        if (!vive_ima_dk3_block(packet->data, packet->size, frame->extended_data[0],
                                words * sizeof(int16_t), HAVE_BIGENDIAN, words)) {
            av_log(avctx, AV_LOG_ERROR, "ERROR: step_index = %i/%i\n",
                   packet->data[14], packet->data[15]);
            return AVERROR_INVALIDDATA;
        }
    } else {
        for (int lane = 0; lane < channels; lane++) {
            ADPCMChannelStatus *s = &c->status[lane];
            uint8_t *dst = frame->extended_data[planar ? lane : 0];
            size_t bytes = count * sizeof(int16_t) * (planar ? 1 : channels);
            uint64_t last, index;
            bool ok;
            if (kind == VIVE_IMA_WAV || kind == VIVE_IMA_XBOX)
                ok = vive_ima_wav_lane(packet->data, packet->size, dst, bytes, kind == VIVE_IMA_XBOX,
                                       avctx->bits_per_coded_sample, channels, lane, HAVE_BIGENDIAN,
                                       count, &last, &index);
            else
                ok = vive_ima_block_lane(packet->data, packet->size, dst, bytes, kind,
                                         channels, lane, HAVE_BIGENDIAN, count, (uint16_t)s->predictor,
                                         s->step_index, &last, &index);
            if (!ok)
                return AVERROR_INVALIDDATA;
            s->predictor = (int16_t)last;
            s->step_index = (int16_t)index;
            if (index > 88) {
                if (kind == VIVE_IMA_SMJPEG || kind == VIVE_IMA_AMV)
                    av_log(avctx, AV_LOG_ERROR, "ERROR: step_index = %i\n", s->step_index);
                else
                    av_log(avctx, AV_LOG_ERROR, "ERROR: step_index[%d] = %i\n", lane, s->step_index);
                return AVERROR_INVALIDDATA;
            }
        }
    }
    if (kind == VIVE_IMA_AMV && (count & 1) && (packet->data[used - 1] & 15)) {
        av_log(avctx, AV_LOG_WARNING, "Last nibble set on packet with odd sample count.\n");
        av_log(avctx, AV_LOG_WARNING, "Sample will be skipped.\n");
    }
    frame->nb_samples = published;
    *got = 1;
    if (used > packet->size) {
        av_log(avctx, AV_LOG_ERROR, "Overread of %d < %d\n", packet->size, (int)used);
        return packet->size;
    }
    return used;
}

#define VIVE_IMA_BLOCK_CALLBACK(name, kind)                                             \
static int vive_ ## name ## _block_frame(AVCodecContext *avctx, AVFrame *frame,          \
                                         int *got, AVPacket *packet)                    \
{                                                                                       \
    return vive_ima_block_frame(avctx, frame, got, packet, kind);                        \
}
VIVE_IMA_BLOCK_CALLBACK(ima_wav,   VIVE_IMA_WAV)
VIVE_IMA_BLOCK_CALLBACK(ima_xbox,  VIVE_IMA_XBOX)
VIVE_IMA_BLOCK_CALLBACK(ima_dk3,   VIVE_IMA_DK3)
VIVE_IMA_BLOCK_CALLBACK(ima_qt,    VIVE_IMA_QT)
VIVE_IMA_BLOCK_CALLBACK(ima_dk4,   VIVE_IMA_DK4)
VIVE_IMA_BLOCK_CALLBACK(ima_dat4,  VIVE_IMA_DAT4)
VIVE_IMA_BLOCK_CALLBACK(ima_rad,   VIVE_IMA_RAD)
VIVE_IMA_BLOCK_CALLBACK(ima_smjpeg, VIVE_IMA_SMJPEG)
VIVE_IMA_BLOCK_CALLBACK(ima_iss,   VIVE_IMA_ISS)
VIVE_IMA_BLOCK_CALLBACK(ima_amv,   VIVE_IMA_AMV)
VIVE_IMA_BLOCK_CALLBACK(4xm,       VIVE_IMA_4XM)
#undef VIVE_IMA_BLOCK_CALLBACK
