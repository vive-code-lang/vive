/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_hdecode_layout(uint64_t job, uint64_t *count, uint64_t *layers, uint64_t *active)
{
    const HEVCContext *s = decode_job(job)->s;
    *count = s->pkt.nb_nals;
    *layers = FF_ARRAY_ELEMS(s->layers);
    *active = s->layers_active_decode;
    return true;
}

bool ff_vive_hdecode_nal(uint64_t job, uint64_t i, uint64_t *kind, uint64_t *layer,
                         uint64_t *temporal, uint64_t *size, uint64_t *raw)
{
    const H2645NAL *n = &decode_job(job)->s->pkt.nals[i];
    *kind = n->type;
    *layer = n->nuh_layer_id;
    *temporal = n->temporal_id;
    *size = n->size;
    *raw = n->raw_size;
    return true;
}

bool ff_vive_hdecode_map(uint64_t job, uint64_t id, uint64_t *index)
{
    const HEVCVPS *vps = decode_job(job)->s->vps;
    *index = vps ? (uint32_t)vps->layer_idx[id] : 0;
    return true;
}

bool ff_vive_hdecode_slice_byte(uint64_t job, uint64_t i, uint64_t *octet, uint64_t *position)
{
    const GetBitContext *gb = &decode_job(job)->s->pkt.nals[i].gb;
    unsigned pos = get_bits_count(gb);
    *octet = gb->buffer[pos >> 3];
    *position = pos & 7;
    return true;
}

bool ff_vive_hdecode_begin(uint64_t job, uint64_t *last)
{
    HEVCContext *s = decode_job(job)->s;
    s->cur_frame = s->collocated_ref = NULL;
    *last = s->last_eos = s->eos;
    s->eos = 0;
    s->slice_initialized = 0;
    return true;
}

bool ff_vive_hdecode_clear_layer(uint64_t job, uint64_t layer)
{
    decode_job(job)->s->layers[layer].cur_frame = NULL;
    return true;
}

bool ff_vive_hdecode_recovery(uint64_t job)
{
    HEVCContext *s = decode_job(job)->s;
    s->recovery_poc = HEVC_RECOVERY_UNSPECIFIED;
    s->sei.recovery_point.has_recovery_poc = 0;
    return true;
}

bool ff_vive_hdecode_eos(uint64_t job, uint64_t last)
{
    HEVCContext *s = decode_job(job)->s;
    if (last)
        s->last_eos = 1;
    else
        s->eos = 1;
    return true;
}

bool ff_vive_hdecode_split(uint64_t job, uint64_t *status)
{
    FFViveHevcDecode *j = decode_job(job);
    HEVCContext *s = j->s;
    int flags = H2645_FLAG_SMALL_PADDING | (H2645_FLAG_IS_NALFF * !!s->is_nalff);
    *status = (uint32_t)ff_h2645_packet_split(&s->pkt, j->in->data, j->in->size, s->avctx,
                                              s->nal_length_size, s->avctx->codec_id, flags);
    return true;
}

bool ff_vive_hdecode_log(uint64_t job, uint64_t event, uint64_t value)
{
    HEVCContext *s = decode_job(job)->s;
    switch (event) {
    case 0: av_log(s->avctx, AV_LOG_ERROR, "Error splitting the input into NAL units.\n"); break;
    case 1: av_log(s->avctx, AV_LOG_WARNING, "Multiple Dolby Vision RPUs found in one AU. Skipping previous.\n"); break;
    case 2: av_log(s->avctx, AV_LOG_WARNING, "Error parsing DOVI NAL unit.\n"); break;
    case 3: av_log(s->avctx, AV_LOG_WARNING, "Error parsing NAL unit #%d.\n", (int)value); break;
    case 4: av_log(s->avctx, AV_LOG_ERROR, "Two slices reporting being the first in the same frame.\n"); break;
    case 5: av_log(s->avctx, AV_LOG_ERROR, "First slice in a frame missing.\n"); break;
    case 6: av_log(s->avctx, AV_LOG_ERROR, "Non-matching NAL types of the VCL NALUs: %d %d\n",
                   (int)value, s->nal_unit_type); break;
    case 7: av_log(s->avctx, AV_LOG_VERBOSE, "Skipping NAL unit %d\n", (int)value); break;
    case 8: av_log(s->avctx, AV_LOG_WARNING, "Skipping invalid undecodable NALU: %d\n", (int)value); break;
    }
    return true;
}

bool ff_vive_hdecode_errors(uint64_t *invalid, uint64_t *nomem)
{
    *invalid = (uint32_t)AVERROR_INVALIDDATA;
    *nomem = (uint32_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_hdecode_rpu_present(uint64_t job, uint64_t *present)
{
    *present = decode_job(job)->s->rpu_buf != NULL;
    return true;
}

bool ff_vive_hdecode_rpu_drop(uint64_t job)
{
    av_buffer_unref(&decode_job(job)->s->rpu_buf);
    return true;
}

bool ff_vive_hdecode_rpu_storage(uint64_t job, uint64_t size, uint64_t *ok)
{
    HEVCContext *s = decode_job(job)->s;
    s->rpu_buf = av_buffer_alloc(size);
    *ok = s->rpu_buf != NULL;
    return true;
}

bool ff_vive_hdecode_rpu_copy(uint64_t job, uint64_t index)
{
    HEVCContext *s = decode_job(job)->s;
    H2645NAL *n = &s->pkt.nals[index];
    return vive_hevc_copy_rpu(n->raw_data, n->raw_size, s->rpu_buf->data, s->rpu_buf->size);
}

bool ff_vive_hdecode_rpu_parse(uint64_t job, uint64_t index, uint64_t *status)
{
    HEVCContext *s = decode_job(job)->s;
    const H2645NAL *n = &s->pkt.nals[index];
    *status = (uint32_t)ff_dovi_rpu_parse(&s->dovi_ctx, n->data + 2, n->size - 2, s->avctx->err_recognition);
    return true;
}

bool ff_vive_hdecode_skip(uint64_t job, uint64_t *level)
{
    *level = (uint32_t)decode_job(job)->s->avctx->skip_frame;
    return true;
}

bool ff_vive_hdecode_select(uint64_t job, uint64_t index, uint64_t *type,
                            uint64_t *layer, uint64_t *temporal)
{
    FFViveHevcDecode *j = decode_job(job);
    j->nal = &j->s->pkt.nals[index];
    j->bits = j->nal->gb;
    *type = j->s->nal_unit_type = j->nal->type;
    *layer = j->s->nuh_layer_id = j->nal->nuh_layer_id;
    *temporal = j->s->temporal_id = j->nal->temporal_id;
    return true;
}

bool ff_vive_hdecode_capabilities(uint64_t job, uint64_t *params, uint64_t *explode)
{
    AVCodecContext *c = decode_job(job)->s->avctx;
    *params = !!FF_HW_HAS_CB(c, decode_params);
    *explode = !!(c->err_recognition & AV_EF_EXPLODE);
    return true;
}

#define HEVC_DECODER_CALL(name, expr)                                        \
    bool ff_vive_hdecode_##name(uint64_t job, uint64_t *status)               \
    {                                                                         \
        FFViveHevcDecode *j = decode_job(job);                                 \
        HEVCContext *s = j->s;                                                \
        *status = (uint32_t)(expr);                                           \
        return true;                                                          \
    }
HEVC_DECODER_CALL(hw_parameters, FF_HW_CALL(s->avctx, decode_params, j->nal->type,
                                            j->nal->raw_data, j->nal->raw_size))
HEVC_DECODER_CALL(vps, ff_hevc_decode_nal_vps(&j->bits, s->avctx, &s->ps))
HEVC_DECODER_CALL(sps, ff_hevc_decode_nal_sps(&j->bits, s->avctx, &s->ps,
                                              j->nal->nuh_layer_id, s->apply_defdispwin))
HEVC_DECODER_CALL(pps, ff_hevc_decode_nal_pps(&j->bits, s->avctx, &s->ps))
HEVC_DECODER_CALL(sei, ff_hevc_decode_nal_sei(&j->bits, s->avctx, &s->sei, &s->ps, s->nal_unit_type))
HEVC_DECODER_CALL(slice_header, hls_slice_header(&s->sh, s, &j->bits))
#undef HEVC_DECODER_CALL

bool ff_vive_hdecode_active(uint64_t job, uint64_t *mask)
{
    *mask = decode_job(job)->s->layers_active_decode;
    return true;
}

bool ff_vive_hdecode_invalidate_slice(uint64_t job)
{
    decode_job(job)->s->slice_initialized = 0;
    return true;
}

bool ff_vive_hdecode_slice_fields(uint64_t job, uint64_t *type, uint64_t *no_rasl,
                                  uint64_t *first, uint64_t *previous, uint64_t *parallel)
{
    const HEVCContext *s = decode_job(job)->s;
    *type = s->sh.slice_type;
    *no_rasl = s->no_rasl_output_flag;
    *first = s->sh.first_slice_in_pic_flag;
    *previous = s->cur_layer;
    *parallel = s->avctx->active_thread_type == FF_THREAD_FRAME;
    return true;
}

bool ff_vive_hdecode_frame_present(uint64_t job, uint64_t layer, uint64_t *present)
{
    *present = decode_job(job)->s->layers[layer].cur_frame != NULL;
    return true;
}

bool ff_vive_hdecode_report(uint64_t job, uint64_t layer)
{
    HEVCFrame *frame = decode_job(job)->s->layers[layer].cur_frame;
    ff_progress_frame_report(&frame->tf, INT_MAX);
    return true;
}

bool ff_vive_hdecode_enter_layer(uint64_t job, uint64_t layer)
{
    decode_job(job)->s->cur_layer = layer;
    return true;
}

bool ff_vive_hdecode_start_frame(uint64_t job, uint64_t layer, uint64_t index, uint64_t *status)
{
    HEVCContext *s = decode_job(job)->s;
    *status = (uint32_t)hevc_frame_start(s, &s->layers[layer], index);
    return true;
}

bool ff_vive_hdecode_first_type(uint64_t job, uint64_t *type)
{
    *type = decode_job(job)->s->first_nal_type;
    return true;
}

bool ff_vive_hdecode_slice_data(uint64_t job, uint64_t layer, uint64_t index, uint64_t *status)
{
    FFViveHevcDecode *j = decode_job(job);
    *status = (uint32_t)decode_slice_data(j->s, &j->s->layers[layer], &j->s->pkt.nals[index], &j->bits);
    return true;
}

bool ff_vive_hdecode_end_frame(uint64_t job, uint64_t layer, uint64_t *status)
{
    HEVCContext *s = decode_job(job)->s;
    *status = (uint32_t)hevc_frame_end(s, &s->layers[layer]);
    return true;
}

bool ff_vive_hdecode_threaded(uint64_t job, uint64_t *enabled)
{
    *enabled = decode_job(job)->s->avctx->active_thread_type == FF_THREAD_FRAME;
    return true;
}
