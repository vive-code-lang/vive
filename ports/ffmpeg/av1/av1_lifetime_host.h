/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "av1_lifetime_api.h"

bool ff_vive_av1l_open(uint64_t codec, uint64_t *status)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    *status = ff_cbs_init(&s->cbc, AV_CODEC_ID_AV1, avctx);
    return true;
}

bool ff_vive_av1l_select(uint64_t codec)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    s->cbc->decompose_unit_types    = decompose_unit_types;
    s->cbc->nb_decompose_unit_types = FF_ARRAY_ELEMS(decompose_unit_types);
    return true;
}

bool ff_vive_av1l_new(uint64_t codec, uint64_t *present)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    s->itut_t35_fifo = av_fifo_alloc2(1, sizeof(AV1RawMetadataITUTT35),
                                      AV_FIFO_FLAG_AUTO_GROW);
    *present = !!s->itut_t35_fifo;
    return true;
}

bool ff_vive_av1l_point(uint64_t codec)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    av_opt_set_int(s->cbc->priv_data, "operating_point", s->operating_point, 0);
    return true;
}

bool ff_vive_av1l_config(uint64_t codec, uint64_t *status)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    *status = ff_cbs_read_extradata_from_codec(s->cbc, &s->current_obu, avctx);
    return true;
}

bool ff_vive_av1l_header(uint64_t codec, uint64_t *present)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    *present = !!((CodedBitstreamAV1Context *)s->cbc->priv_data)->sequence_header;
    return true;
}

bool ff_vive_av1l_apply(uint64_t codec, uint64_t *status)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    *status = set_context_with_sequence(avctx, ((CodedBitstreamAV1Context *)s->cbc->priv_data)->sequence_header);
    return true;
}

bool ff_vive_av1l_report(uint64_t codec, uint64_t reason)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    static const char *const messages[] = {"Failed to read extradata.", "No sequence header available in extradata.", "Failed to set decoder context."};
    av_log(avctx, AV_LOG_WARNING, "%s\n", messages[reason]);
    return true;
}

bool ff_vive_av1l_fragment_reset(uint64_t codec)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    ff_cbs_fragment_reset(&s->current_obu);
    return true;
}

bool ff_vive_av1l_dovi(uint64_t codec, uint64_t profile, uint64_t *size, uint64_t *needed)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    s->dovi.logctx = avctx;
    s->dovi.cfg.dv_profile = profile;
    const AVPacketSideData *sd = ff_get_coded_side_data(avctx, AV_PKT_DATA_DOVI_CONF);
    *size = sd ? sd->size : 0;
    *needed = sizeof(s->dovi.cfg);
    return true;
}

bool ff_vive_av1l_dovi_load(uint64_t codec)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    const AVPacketSideData *sd = ff_get_coded_side_data(avctx, AV_PKT_DATA_DOVI_CONF);
    s->dovi.cfg = *(const AVDOVIDecoderConfigurationRecord *)sd->data;
    return true;
}

bool ff_vive_av1l_drop_frame(uint64_t codec, uint64_t index)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    av1_frame_unref(index == AV1_NUM_REF_FRAMES ? &s->cur_frame : &s->ref[index]);
    return true;
}

bool ff_vive_av1l_drop_coded(uint64_t codec)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    av_buffer_unref(&s->seq_data_ref);
    av_refstruct_unref(&s->seq_ref);
    av_refstruct_unref(&s->header_ref);
    av_refstruct_unref(&s->cll_ref);
    av_refstruct_unref(&s->mdcv_ref);
    av_freep(&s->tile_group_info);
    return true;
}

bool ff_vive_av1l_discard(uint64_t codec, uint64_t *status)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    AV1RawMetadataITUTT35 md;
    int ret = av_fifo_read(s->itut_t35_fifo, &md, 1);
    if (ret >= 0) av_buffer_unref(&md.payload_ref);
    *status = ret;
    return true;
}

bool ff_vive_av1l_queue_free(uint64_t codec)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    av_fifo_freep2(&s->itut_t35_fifo);
    return true;
}

bool ff_vive_av1l_close(uint64_t codec)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    ff_cbs_fragment_free(&s->current_obu);
    ff_cbs_close(&s->cbc);
    ff_dovi_ctx_unref(&s->dovi);
    return true;
}

bool ff_vive_av1l_clear(uint64_t codec)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    s->operating_point_idc = 0;
    s->nb_unit = s->start_unit = 0;
    s->raw_frame_header = NULL;
    s->raw_seq = NULL;
    s->cll = NULL;
    s->mdcv = NULL;
    return true;
}

bool ff_vive_av1l_flush(uint64_t codec, uint64_t *hardware)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    AV1DecContext *s = avctx->priv_data;
    ff_cbs_flush(s->cbc);
    *hardware = !!FF_HW_HAS_CB(avctx, flush);
    return true;
}

bool ff_vive_av1l_hw_flush(uint64_t codec)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)codec;
    FF_HW_SIMPLE_CALL(avctx, flush);
    return true;
}

static av_cold int av1_decode_init(AVCodecContext *avctx)
{
    AV1DecContext *s = avctx->priv_data;
    int size = avctx->extradata ? avctx->extradata_size : 0;
    uint64_t status;
    s->avctx = avctx;
    s->pkt = avctx->internal->in_pkt;
    s->pix_fmt = AV_PIX_FMT_NONE;
    return vive_av1_open((uintptr_t)avctx, size, size ? avctx->extradata[0] : 0, AVERROR(ENOMEM), &status)
        ? (int)status : AVERROR_INVALIDDATA;
}

static av_cold int av1_decode_free(AVCodecContext *avctx)
{
    AV1DecContext *s = avctx->priv_data;
    vive_av1_close((uintptr_t)avctx, !!s->itut_t35_fifo);
    return 0;
}

static av_cold void av1_decode_flush(AVCodecContext *avctx)
{
    vive_av1_flush((uintptr_t)avctx);
}
