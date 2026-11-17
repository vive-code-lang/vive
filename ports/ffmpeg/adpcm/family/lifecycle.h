/* SPDX-License-Identifier: LGPL-2.1-or-later */
static void vive_adpcm_flush(AVCodecContext *avctx)
{
    ADPCMDecodeContext *ctx = avctx->priv_data;
    uint64_t seeded, version, first, second, index0, index1, step;

    memset(ctx, 0, sizeof(*ctx));
    if (!vive_adpcm_seed(avctx->extradata, avctx->extradata ? avctx->extradata_size : 0,
                         avctx->codec_id - AV_CODEC_ID_ADPCM_IMA_QT, &seeded, &version,
                         &first, &second, &index0, &index1, &step))
        return;
    ctx->has_status = seeded;
    ctx->vqa_version = version;
    ctx->status[0].predictor = (int32_t)first;
    ctx->status[1].predictor = (int32_t)second;
    ctx->status[0].step_index = index0;
    ctx->status[1].step_index = index1;
    ctx->status[0].step = ctx->status[1].step = step;
}

static int vive_adpcm_open(AVCodecContext *avctx)
{
    ADPCMDecodeContext *ctx = avctx->priv_data;
    uint64_t error, planar;
    int channels = avctx->ch_layout.nb_channels;

    vive_adpcm_flush(avctx);
    if (!vive_adpcm_admit(avctx->codec->id - AV_CODEC_ID_ADPCM_IMA_QT,
                          (uint32_t)channels, (uint32_t)avctx->bits_per_coded_sample,
                          (uint32_t)avctx->block_align, ctx->vqa_version, &error, &planar))
        return AVERROR_INVALIDDATA;
    switch (error) {
    case 0:
        avctx->sample_fmt = planar ? AV_SAMPLE_FMT_S16P : AV_SAMPLE_FMT_S16;
        return 0;
    case 1:
        av_log(avctx, AV_LOG_ERROR, "Invalid number of channels\n");
        return AVERROR(EINVAL);
    case 3:
        avpriv_request_sample(avctx, "channel count %d", channels);
        return AVERROR_PATCHWELCOME;
    default:
        return AVERROR_INVALIDDATA;
    }
}
