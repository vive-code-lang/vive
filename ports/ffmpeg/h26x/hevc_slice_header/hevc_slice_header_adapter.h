/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <slice_header_job.h>

#define JOB(ref) ((ViveSliceHeaderJob *)(uintptr_t)(ref))
#define FIELD(name, ...) bool ff_vive_sh_##name(__VA_ARGS__); bool ff_vive_sh_##name(__VA_ARGS__)
FIELD(context, uint64_t ref, uint64_t *nal, uint64_t *layer, uint64_t *eos, uint64_t *initialized, uint64_t *strict)
{
    const HEVCContext *s = JOB(ref)->decoder;
    *nal = s->nal_unit_type; *layer = s->nuh_layer_id; *eos = s->last_eos;
    *initialized = s->slice_initialized; *strict = !!(s->avctx->err_recognition & AV_EF_EXPLODE);
    return true;
}
FIELD(select, uint64_t ref, uint64_t id, uint64_t *present, uint64_t *active)
{
    ViveSliceHeaderJob *j = JOB(ref);
    j->pps = j->decoder->ps.pps_list[id];
    *present = j->pps != NULL;
    *active = j->pps == j->decoder->pps;
    return true;
}
FIELD(geometry, uint64_t ref, uint64_t *cols, uint64_t *rows, uint64_t *dependent, uint64_t *extra,
      uint64_t *current, uint64_t *output, uint64_t *separate)
{
    ViveSliceHeaderJob *j = JOB(ref);
    j->sps = j->pps->sps;
    j->vps = j->sps->vps;
    j->layer = j->vps->layer_idx[j->decoder->nuh_layer_id];
    *cols = j->sps->ctb_width; *rows = j->sps->ctb_height;
    *dependent = j->pps->dependent_slice_segments_enabled_flag; *extra = j->pps->num_extra_slice_header_bits;
    *current = j->pps->pps_curr_pic_ref_enabled_flag; *output = j->pps->output_flag_present_flag;
    *separate = j->sps->separate_colour_plane;
    return true;
}
FIELD(poc_config, uint64_t ref, uint64_t *mask, uint64_t *index, uint64_t *bits, uint64_t *old,
      uint64_t *previous, uint64_t *refs, uint64_t *temporal)
{
    ViveSliceHeaderJob *j = JOB(ref);
    *mask = j->vps->poc_lsb_not_present; *index = j->layer; *bits = j->sps->log2_max_poc_lsb;
    *old = (int64_t)j->sh->poc; *previous = (int64_t)j->decoder->poc_tid0;
    *refs = j->sps->nb_st_rps; *temporal = j->sps->temporal_mvp_enabled;
    return true;
}
FIELD(poc_value, uint64_t ref, uint64_t previous, uint64_t low, uint64_t nal, uint64_t *value)
{
    *value = (int64_t)ff_hevc_compute_poc(JOB(ref)->sps, (int)previous, low, nal);
    return true;
}
#define READER(name, call) FIELD(name, uint64_t ref, uint64_t pos, uint64_t *ret, uint64_t *next) \
    { ViveSliceHeaderJob *j = JOB(ref); ff_vive_h26x_at(j->gb, pos); \
      *ret = (int64_t)(call); *next = get_bits_count(j->gb); return true; }
READER(embedded_rps, ff_hevc_decode_short_term_rps(j->gb, j->decoder->avctx, &j->sh->slice_rps, j->sps, 1))
READER(long_rps, decode_lt_rps(j->sps, &j->sh->long_term_rps, j->gb, j->sh->poc, j->sh->pic_order_cnt_lsb))
READER(weights, pred_weight_table(j->sh, j->decoder->avctx, j->sps, j->gb))
#undef READER
FIELD(pin_embedded, uint64_t ref) { JOB(ref)->sh->short_term_rps = &JOB(ref)->sh->slice_rps; return true; }
FIELD(pin_sps, uint64_t ref, uint64_t idx) { JOB(ref)->sh->short_term_rps = &JOB(ref)->sps->st_rps[idx]; return true; }
FIELD(clear_rps, uint64_t ref)
{
    JOB(ref)->sh->short_term_rps = NULL;
    JOB(ref)->sh->long_term_rps.nb_refs = 0;
    return true;
}
FIELD(inter_layers, uint64_t ref, uint64_t *direct, uint64_t *active)
{
    ViveSliceHeaderJob *j = JOB(ref);
    *direct = j->vps->num_direct_ref_layers[j->layer]; *active = j->vps->default_ref_layers_active;
    return true;
}
FIELD(filter_config, uint64_t ref, uint64_t *sao, uint64_t *chroma)
{
    *sao = JOB(ref)->sps->sao_enabled; *chroma = JOB(ref)->sps->chroma_format_idc; return true;
}
FIELD(sao_flags, uint64_t ref, uint64_t *y, uint64_t *c)
{
    *y = JOB(ref)->sh->slice_sample_adaptive_offset_flag[0];
    *c = JOB(ref)->sh->slice_sample_adaptive_offset_flag[1];
    return true;
}
FIELD(ref_config, uint64_t ref, uint64_t *n0, uint64_t *n1, uint64_t *modify, uint64_t *cabac,
      uint64_t *weighted, uint64_t *bipred, uint64_t *resolution)
{
    const HEVCPPS *p = JOB(ref)->pps;
    *n0 = p->num_ref_idx_l0_default_active; *n1 = p->num_ref_idx_l1_default_active;
    *modify = p->lists_modification_present_flag; *cabac = p->cabac_init_present_flag;
    *weighted = p->weighted_pred_flag; *bipred = p->weighted_bipred_flag;
    *resolution = JOB(ref)->sps->motion_vector_resolution_control_idc;
    return true;
}
FIELD(frame_refs, uint64_t ref, uint64_t *count)
{
    ViveSliceHeaderJob *j = JOB(ref); *count = ff_hevc_frame_nb_refs(j->sh, j->pps, j->layer); return true;
}
FIELD(have_mvp, uint64_t ref, uint64_t *flag) { *flag = JOB(ref)->sh->slice_temporal_mvp_enabled_flag; return true; }
FIELD(qp_config, uint64_t ref, uint64_t *chroma, uint64_t *act, uint64_t *list, uint64_t *control,
      uint64_t *override, uint64_t *dbf, uint64_t *beta, uint64_t *tc, uint64_t *across)
{
    const HEVCPPS *p = JOB(ref)->pps;
    *chroma = p->pic_slice_level_chroma_qp_offsets_present_flag; *act = p->pps_slice_act_qp_offsets_present_flag;
    *list = p->chroma_qp_offset_list_enabled_flag; *control = p->deblocking_filter_control_present_flag;
    *override = p->deblocking_filter_override_enabled_flag; *dbf = p->disable_dbf;
    *beta = (int64_t)p->beta_offset; *tc = (int64_t)p->tc_offset; *across = p->seq_loop_filter_across_slices_enabled_flag;
    return true;
}
FIELD(tail_config, uint64_t ref, uint64_t *extension, uint64_t *initial, uint64_t *delta,
      uint64_t *offset, uint64_t *addr, uint64_t *dep)
{
    ViveSliceHeaderJob *j = JOB(ref);
    *extension = j->pps->slice_header_extension_present_flag; *initial = (int64_t)j->pps->pic_init_qp_minus26;
    *delta = (int64_t)j->sh->slice_qp_delta; *offset = j->sps->qp_bd_offset;
    *addr = j->sh->slice_segment_addr; *dep = j->sh->dependent_slice_segment_flag; return true;
}
FIELD(tile_addr, uint64_t ref, uint64_t addr, uint64_t *ts) { *ts = JOB(ref)->pps->ctb_addr_rs_to_ts[addr]; return true; }
FIELD(list_entry, uint64_t ref, uint64_t list, uint64_t i, uint64_t v) { JOB(ref)->sh->list_entry_lx[list][i] = v; return true; }

#define SCALAR(field) FIELD(put_##field, uint64_t ref, uint64_t v) { JOB(ref)->sh->field = v; return true; }
SCALAR(first_slice_in_pic_flag) SCALAR(no_output_of_prior_pics_flag) SCALAR(pps_id)
SCALAR(dependent_slice_segment_flag) SCALAR(slice_segment_addr) SCALAR(slice_addr) SCALAR(slice_type)
SCALAR(pic_output_flag) SCALAR(colour_plane_id) SCALAR(pic_order_cnt_lsb) SCALAR(poc)
SCALAR(short_term_ref_pic_set_sps_flag) SCALAR(short_term_ref_pic_set_size) SCALAR(long_term_ref_pic_set_size)
SCALAR(slice_temporal_mvp_enabled_flag) SCALAR(inter_layer_pred) SCALAR(mvd_l1_zero_flag)
SCALAR(cabac_init_flag) SCALAR(collocated_ref_idx) SCALAR(collocated_list) SCALAR(max_num_merge_cand)
SCALAR(use_integer_mv_flag) SCALAR(slice_qp_delta) SCALAR(slice_cb_qp_offset) SCALAR(slice_cr_qp_offset)
SCALAR(slice_act_y_qp_offset) SCALAR(slice_act_cb_qp_offset) SCALAR(slice_act_cr_qp_offset)
SCALAR(cu_chroma_qp_offset_enabled_flag) SCALAR(disable_deblocking_filter_flag) SCALAR(beta_offset)
SCALAR(tc_offset) SCALAR(slice_loop_filter_across_slices_enabled_flag) SCALAR(data_offset)
SCALAR(slice_qp) SCALAR(slice_ctb_addr_rs)
#undef SCALAR
#define INDEXED(field) FIELD(put_##field, uint64_t ref, uint64_t i, uint64_t v) { JOB(ref)->sh->field[i] = v; return true; }
INDEXED(nb_refs) INDEXED(slice_sample_adaptive_offset_flag) INDEXED(rpl_modification_flag)
#undef INDEXED
FIELD(report, uint64_t ref, uint64_t code, uint64_t a, uint64_t b)
{
    AVCodecContext *ctx = JOB(ref)->decoder->avctx;
    switch (code) {
    case 0: av_log(ctx, AV_LOG_ERROR, "PPS id out of range: %d\n", (int)a); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "PPS changed between slices.\n"); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "Independent slice segment missing.\n"); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "Invalid slice segment address: %u.\n", (unsigned)a); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "Unknown slice type: %d.\n", (int)a); break;
    case 5: av_log(ctx, AV_LOG_ERROR, "Inter slices in an IRAP frame.\n"); break;
    case 7: av_log(ctx, AV_LOG_WARNING, "Ignoring POC change between slices: %d -> %d\n", (int)a, (int)b); break;
    case 8: av_log(ctx, AV_LOG_ERROR, "No ref lists in the SPS.\n"); break;
    case 9: av_log(ctx, AV_LOG_WARNING, "Invalid long term RPS.\n"); break;
    case 10: av_log(ctx, AV_LOG_ERROR, "NumDirectRefLayers>1 not supported\n"); break;
    case 11: av_log(ctx, AV_LOG_ERROR, "Too many refs: %d/%d.\n", (int)a, (int)b); break;
    case 12: av_log(ctx, AV_LOG_ERROR, "Zero refs for a frame with P or B slices.\n"); break;
    case 13: av_log(ctx, AV_LOG_ERROR, "Invalid collocated_ref_idx: %d.\n", (int)a); break;
    case 14: av_log(ctx, AV_LOG_ERROR, "Invalid number of merging MVP candidates: %d.\n", (int)a); break;
    case 15: av_log(ctx, AV_LOG_ERROR, "Invalid slice cx qp offset.\n"); break;
    case 16: av_log(ctx, AV_LOG_ERROR, "Invalid deblock filter offsets: %d, %d\n", (int)a, (int)b); break;
    case 17: av_log(ctx, AV_LOG_ERROR, "too many slice_header_extension_data_bytes\n"); break;
    case 18: av_log(ctx, AV_LOG_ERROR, "alignment_bit_equal_to_one=0\n"); break;
    case 19: av_log(ctx, AV_LOG_ERROR, "Overread slice header by %d bits\n", (int)a); break;
    case 20: av_log(ctx, AV_LOG_ERROR, "The slice_qp %d is outside the valid range [%d, 51].\n", (int)a, (int)b); break;
    case 21: av_log(ctx, AV_LOG_ERROR, "Impossible slice segment.\n"); break;
    }
    return true;
}
#undef FIELD
#undef JOB
