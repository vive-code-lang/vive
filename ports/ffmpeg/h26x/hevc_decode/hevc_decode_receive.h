/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_hreceive_begin(uint64_t job, uint64_t *queued, uint64_t *eof, uint64_t *again)
{
    HEVCContext *s = decode_job(job)->s;
    s->pkt_dts = AV_NOPTS_VALUE;
    *queued = av_container_fifo_can_read(s->output_fifo);
    *eof = (uint32_t)AVERROR_EOF;
    *again = (uint32_t)AVERROR(EAGAIN);
    return true;
}

bool ff_vive_hreceive_input(uint64_t job, uint64_t *status)
{
    FFViveHevcDecode *j = decode_job(job);
    av_packet_unref(j->in);
    *status = (uint32_t)ff_decode_get_packet(j->s->avctx, j->in);
    return true;
}

bool ff_vive_hreceive_drain(uint64_t job, uint64_t *status)
{
    HEVCContext *s = decode_job(job)->s;
    *status = (uint32_t)ff_hevc_output_frames(s, s->layers_active_decode, s->layers_active_output, 0, 0, 0);
    return true;
}

bool ff_vive_hreceive_dts(uint64_t job)
{
    FFViveHevcDecode *j = decode_job(job);
    j->s->pkt_dts = j->in->dts;
    return true;
}

bool ff_vive_hreceive_extra(uint64_t job, uint64_t *present, uint64_t *size)
{
    FFViveHevcDecode *j = decode_job(job);
    j->side = av_packet_get_side_data(j->in, AV_PKT_DATA_NEW_EXTRADATA, &j->side_size);
    *present = j->side != NULL;
    *size = j->side_size;
    return true;
}

bool ff_vive_hreceive_apply_extra(uint64_t job, uint64_t *status)
{
    FFViveHevcDecode *j = decode_job(job);
    *status = (uint32_t)hevc_decode_extradata(j->s, j->side, j->side_size, 0);
    return true;
}

bool ff_vive_hreceive_configuration(uint64_t job, uint64_t *present, uint64_t *size, uint64_t *needed)
{
    FFViveHevcDecode *j = decode_job(job);
    j->side = av_packet_get_side_data(j->in, AV_PKT_DATA_DOVI_CONF, &j->side_size);
    *present = j->side != NULL;
    *size = j->side_size;
    *needed = sizeof(j->s->dovi_ctx.cfg);
    return true;
}

bool ff_vive_hreceive_apply_configuration(uint64_t job, uint64_t *previous)
{
    FFViveHevcDecode *j = decode_job(job);
    *previous = j->s->dovi_ctx.cfg.dv_profile;
    j->s->dovi_ctx.cfg = *(AVDOVIDecoderConfigurationRecord *)j->side;
    return true;
}

bool ff_vive_hreceive_configuration_note(uint64_t job, uint64_t previous)
{
    HEVCContext *s = decode_job(job)->s;
    av_log(s->avctx, AV_LOG_DEBUG, "New DOVI configuration record from input packet (profile %d -> %u).\n",
           (int)previous, s->dovi_ctx.cfg.dv_profile);
    return true;
}

bool ff_vive_hreceive_take(uint64_t job, uint64_t *status)
{
    FFViveHevcDecode *j = decode_job(job);
    *status = (uint32_t)av_container_fifo_read(j->s->output_fifo, j->out, 0);
    return true;
}

bool ff_vive_hreceive_grain(uint64_t job, uint64_t *enabled)
{
    *enabled = !!(decode_job(job)->s->avctx->export_side_data & AV_CODEC_EXPORT_DATA_FILM_GRAIN);
    return true;
}

bool ff_vive_hreceive_remove_grain(uint64_t job)
{
    av_frame_remove_side_data(decode_job(job)->out, AV_FRAME_DATA_FILM_GRAIN_PARAMS);
    return true;
}

bool ff_vive_hreceive_draining(uint64_t job, uint64_t *enabled)
{
    *enabled = decode_job(job)->s->avctx->internal->draining;
    return true;
}

static int hevc_surface_receive(AVCodecContext *avctx, AVFrame *frame)
{
    FFViveHevcDecode job = { .s = avctx->priv_data, .out = frame, .in = avctx->internal->in_pkt };
    uint64_t status;
    return vive_hevc_receive((uintptr_t)&job, &status) ? (int32_t)status : AVERROR_INVALIDDATA;
}
