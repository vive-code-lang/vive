/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_pps.h>

typedef struct VivePPSReader {
    GetBitContext *gb;
    AVCodecContext *avctx;
    HEVCParamSets *sets;
    HEVCPPS *pps;
    const HEVCSPS *sps;
    const HEVCVPS *vps;
    ptrdiff_t bytes;
} VivePPSReader;

/* Each service operates on FFmpeg's private bitreader, refcounted object,
 * or one concrete ABI field. The Surface procedure owns the parse order. */
#define INPUT(r) ((VivePPSReader *)(uintptr_t)(r))
#define GETTER(name, expr) \
    bool ff_vive_pps_##name(uint64_t r, uint64_t *out); \
    bool ff_vive_pps_##name(uint64_t r, uint64_t *out) \
    { VivePPSReader *input = INPUT(r); *out = (int64_t)(expr); return true; }
GETTER(bit, get_bits1(input->gb))
GETTER(ue, get_ue_golomb(input->gb))
GETTER(ue_long, get_ue_golomb_long(input->gb))
GETTER(ue31, get_ue_golomb_31(input->gb))
GETTER(se, get_se_golomb(input->gb))
GETTER(se_long, get_se_golomb_long(input->gb))
GETTER(remaining, get_bits_left(input->gb))
GETTER(setup, setup_pps(input->avctx, input->gb, input->pps, input->sps))
#undef GETTER

#define SERVICE(name, ...) bool ff_vive_pps_##name(__VA_ARGS__); bool ff_vive_pps_##name(__VA_ARGS__)
SERVICE(drop_sps, uint64_t object)
{
    av_refstruct_unref(&((HEVCPPS *)(uintptr_t)object)->sps);
    return true;
}
#define FREE_MEMBER(field) SERVICE(free_##field, uint64_t object) \
    { av_freep(&((HEVCPPS *)(uintptr_t)object)->field); return true; }
FREE_MEMBER(column_width) FREE_MEMBER(row_height) FREE_MEMBER(col_bd) FREE_MEMBER(row_bd)
FREE_MEMBER(col_idxX) FREE_MEMBER(ctb_addr_rs_to_ts) FREE_MEMBER(ctb_addr_ts_to_rs)
FREE_MEMBER(tile_pos_rs) FREE_MEMBER(tile_id) FREE_MEMBER(min_tb_addr_zs_tab) FREE_MEMBER(data)
#undef FREE_MEMBER

SERVICE(bits, uint64_t r, uint64_t width, uint64_t *out)
{
    *out = get_bits(INPUT(r)->gb, width);
    return true;
}
SERVICE(skip, uint64_t r, uint64_t width)
{
    skip_bits(INPUT(r)->gb, width);
    return true;
}
SERVICE(stored, uint64_t r, uint64_t id, uint64_t *same_size)
{
    const HEVCPPS *old = INPUT(r)->sets->pps_list[id];
    *same_size = old && old->data_size == INPUT(r)->bytes;
    return true;
}
SERVICE(same, uint64_t r, uint64_t id, uint64_t *equal)
{
    VivePPSReader *i = INPUT(r);
    *equal = !memcmp(i->sets->pps_list[id]->data, i->gb->buffer, i->bytes);
    return true;
}
SERVICE(new, uint64_t r, uint64_t *ok)
{
    VivePPSReader *i = INPUT(r);
    i->pps = av_refstruct_alloc_ext(sizeof(*i->pps), 0, NULL, hevc_pps_free);
    *ok = i->pps != NULL;
    return true;
}
SERVICE(copy, uint64_t r, uint64_t *ok)
{
    VivePPSReader *i = INPUT(r);
    i->pps->data_size = i->bytes;
    i->pps->data = av_memdup(i->gb->buffer, i->bytes);
    *ok = i->pps->data != NULL;
    return true;
}
SERVICE(attach_sps, uint64_t r, uint64_t id, uint64_t *found)
{
    VivePPSReader *i = INPUT(r);
    i->sps = i->sets->sps_list[id];
    *found = i->sps != NULL;
    if (i->sps) {
        i->vps = i->sets->vps_list[i->sps->vps_id];
        i->pps->sps = av_refstruct_ref_c(i->sps);
    }
    return true;
}
SERVICE(geometry, uint64_t r, uint64_t *width, uint64_t *height, uint64_t *diff, uint64_t *ctb, uint64_t *profile)
{
    const HEVCSPS *s = INPUT(r)->sps;
    *width = s->ctb_width;
    *height = s->ctb_height;
    *diff = s->log2_diff_max_min_coding_block_size;
    *ctb = s->log2_ctb_size;
    *profile = s->ptl.general_ptl.profile_idc;
    return true;
}
SERVICE(allocate_tiles, uint64_t r, uint64_t *ok)
{
    HEVCPPS *p = INPUT(r)->pps;
    p->column_width = av_malloc_array(p->num_tile_columns, sizeof(*p->column_width));
    p->row_height = av_malloc_array(p->num_tile_rows, sizeof(*p->row_height));
    *ok = p->column_width && p->row_height;
    return true;
}
SERVICE(depths, uint64_t r, uint64_t *luma, uint64_t *chroma, uint64_t *skip)
{
    const HEVCSPS *s = INPUT(r)->sps;
    *luma = s->bit_depth;
    *chroma = s->bit_depth_chroma;
    *skip = INPUT(r)->pps->transform_skip_enabled_flag;
    return true;
}
SERVICE(max_layers, uint64_t r, uint64_t *layers)
{
    *layers = INPUT(r)->vps->vps_max_layers;
    return true;
}
SERVICE(skip_span, uint64_t r, uint64_t count)
{
    skip_bits_long(INPUT(r)->gb, count);
    return true;
}
SERVICE(palette, uint64_t r, uint64_t component, uint64_t at, uint64_t value)
{
    INPUT(r)->pps->pps_palette_predictor_initializer[component][at] = value;
    return true;
}
SERVICE(tile_size, uint64_t r, uint64_t axis, uint64_t slot, uint64_t size)
{
    HEVCPPS *p = INPUT(r)->pps;
    (axis ? p->row_height : p->column_width)[slot] = size;
    return true;
}
SERVICE(scaling, uint64_t r, uint64_t *ret)
{
    VivePPSReader *i = INPUT(r);
    set_default_scaling_list_data(&i->pps->scaling_list);
    *ret = (int64_t)scaling_list_data(i->gb, i->avctx, &i->pps->scaling_list, i->sps);
    return true;
}
SERVICE(install, uint64_t r, uint64_t id)
{
    VivePPSReader *i = INPUT(r);
    av_refstruct_unref(&i->sets->pps_list[id]);
    i->sets->pps_list[id] = i->pps;
    i->pps = NULL;
    return true;
}
SERVICE(log, uint64_t r, uint64_t msg, uint64_t a, uint64_t b)
{
    AVCodecContext *ctx = INPUT(r)->avctx;
    switch (msg) {
    case 0: av_log(ctx, AV_LOG_DEBUG, "Decoding PPS\n"); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "PPS id out of range: %d\n", (int)a); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "SPS id out of range: %d\n", (int)a); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "SPS %u does not exist.\n", (unsigned)a); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "Too many default refs in PPS: %d/%d.\n", (int)a, (int)b); break;
    case 5: av_log(ctx, AV_LOG_ERROR, "diff_cu_qp_delta_depth %d is invalid\n", (int)a); break;
    case 6: av_log(ctx, AV_LOG_ERROR, "pps_cb_qp_offset out of range: %d\n", (int)a); break;
    case 7: av_log(ctx, AV_LOG_ERROR, "pps_cr_qp_offset out of range: %d\n", (int)a); break;
    case 8: av_log(ctx, AV_LOG_ERROR, "num_tile_columns_minus1 out of range: %d\n", (int)a); break;
    case 9: av_log(ctx, AV_LOG_ERROR, "num_tile_rows_minus1 out of range: %d\n", (int)a); break;
    case 10: av_log(ctx, AV_LOG_ERROR, "Invalid tile widths.\n"); break;
    case 11: av_log(ctx, AV_LOG_ERROR, "Invalid tile heights.\n"); break;
    case 12: av_log(ctx, AV_LOG_ERROR, "pps_beta_offset_div2 out of range: %d\n", (int)a); break;
    case 13: av_log(ctx, AV_LOG_ERROR, "pps_tc_offset_div2 out of range: %d\n", (int)a); break;
    case 14: av_log(ctx, AV_LOG_ERROR, "log2_parallel_merge_level_minus2 out of range: %d\n", (int)a); break;
    case 16: av_log(ctx, AV_LOG_ERROR, "num_cm_ref_layers_minus1 shall be in the range [0, 61].\n"); break;
    case 17: av_log(ctx, AV_LOG_ERROR, "chroma_qp_offset_list_len_minus1 shall be in the range [0, 5].\n"); break;
    case 18: av_log(ctx, AV_LOG_WARNING, "cb_qp_offset_list not tested yet.\n"); break;
    case 19: av_log(ctx, AV_LOG_ERROR, "PpsActQpOffsetY/Cb/Cr shall be in the range of [-12, 12].\n"); break;
    case 20: av_log(ctx, AV_LOG_ERROR, "pps_num_palette_predictor_initializers out of range: %u\n", (unsigned)a); break;
    case 15: av_log(ctx, AV_LOG_WARNING, "Overread PPS by %d bits\n", (int)a); break;
    }
    return true;
}

#define SCALAR(field) SERVICE(put_##field, uint64_t r, uint64_t v) { INPUT(r)->pps->field = v; return true; }
SCALAR(pps_id) SCALAR(sps_id) SCALAR(loop_filter_across_tiles_enabled_flag)
SCALAR(num_tile_columns) SCALAR(num_tile_rows) SCALAR(uniform_spacing_flag)
SCALAR(disable_dbf) SCALAR(beta_offset) SCALAR(tc_offset)
SCALAR(log2_max_transform_skip_block_size) SCALAR(dependent_slice_segments_enabled_flag)
SCALAR(output_flag_present_flag) SCALAR(num_extra_slice_header_bits) SCALAR(sign_data_hiding_flag)
SCALAR(cabac_init_present_flag) SCALAR(num_ref_idx_l0_default_active) SCALAR(num_ref_idx_l1_default_active)
SCALAR(pic_init_qp_minus26) SCALAR(constrained_intra_pred_flag) SCALAR(transform_skip_enabled_flag)
SCALAR(cu_qp_delta_enabled_flag) SCALAR(diff_cu_qp_delta_depth) SCALAR(cb_qp_offset) SCALAR(cr_qp_offset)
SCALAR(pic_slice_level_chroma_qp_offsets_present_flag) SCALAR(weighted_pred_flag) SCALAR(weighted_bipred_flag)
SCALAR(transquant_bypass_enable_flag) SCALAR(tiles_enabled_flag) SCALAR(entropy_coding_sync_enabled_flag)
SCALAR(seq_loop_filter_across_slices_enabled_flag) SCALAR(deblocking_filter_control_present_flag)
SCALAR(deblocking_filter_override_enabled_flag) SCALAR(scaling_list_data_present_flag)
SCALAR(lists_modification_present_flag) SCALAR(log2_parallel_merge_level)
SCALAR(slice_header_extension_present_flag) SCALAR(pps_extension_present_flag)
SCALAR(pps_range_extensions_flag) SCALAR(pps_multilayer_extension_flag)
SCALAR(pps_3d_extension_flag) SCALAR(pps_scc_extension_flag)
SCALAR(cross_component_prediction_enabled_flag) SCALAR(chroma_qp_offset_list_enabled_flag) SCALAR(diff_cu_chroma_qp_offset_depth)
SCALAR(chroma_qp_offset_list_len_minus1) SCALAR(log2_sao_offset_scale_luma) SCALAR(log2_sao_offset_scale_chroma)
SCALAR(poc_reset_info_present_flag) SCALAR(pps_infer_scaling_list_flag) SCALAR(pps_scaling_list_ref_layer_id)
SCALAR(num_ref_loc_offsets) SCALAR(colour_mapping_enabled_flag) SCALAR(num_cm_ref_layers)
SCALAR(cm_octant_depth) SCALAR(cm_y_part_num_log2) SCALAR(luma_bit_depth_cm_input)
SCALAR(chroma_bit_depth_cm_input) SCALAR(luma_bit_depth_cm_output) SCALAR(chroma_bit_depth_cm_output)
SCALAR(cm_res_quant_bits) SCALAR(cm_delta_flc_bits) SCALAR(cm_adapt_threshold_u_delta)
SCALAR(cm_adapt_threshold_v_delta) SCALAR(pps_bit_depth_for_depth_layers_minus8) SCALAR(pps_curr_pic_ref_enabled_flag)
SCALAR(residual_adaptive_colour_transform_enabled_flag) SCALAR(pps_slice_act_qp_offsets_present_flag) SCALAR(pps_act_y_qp_offset)
SCALAR(pps_act_cb_qp_offset) SCALAR(pps_act_cr_qp_offset) SCALAR(pps_palette_predictor_initializers_present_flag)
SCALAR(pps_num_palette_predictor_initializers) SCALAR(monochrome_palette_flag) SCALAR(luma_bit_depth_entry)
SCALAR(chroma_bit_depth_entry)
#define INDEXED(field) SERVICE(put_##field, uint64_t r, uint64_t i, uint64_t v) { INPUT(r)->pps->field[i] = v; return true; }
INDEXED(cb_qp_offset_list) INDEXED(cr_qp_offset_list) INDEXED(ref_loc_offset_layer_id)
INDEXED(scaled_ref_layer_offset_present_flag) INDEXED(scaled_ref_layer_left_offset) INDEXED(scaled_ref_layer_top_offset)
INDEXED(scaled_ref_layer_right_offset) INDEXED(scaled_ref_layer_bottom_offset) INDEXED(ref_region_offset_present_flag)
INDEXED(ref_region_left_offset) INDEXED(ref_region_top_offset) INDEXED(ref_region_right_offset)
INDEXED(ref_region_bottom_offset) INDEXED(resample_phase_set_present_flag) INDEXED(phase_hor_luma)
INDEXED(phase_ver_luma) INDEXED(phase_hor_chroma) INDEXED(phase_ver_chroma)
INDEXED(cm_ref_layer_id)
#undef INDEXED
#undef SCALAR
#undef SERVICE
#undef INPUT

int ff_hevc_decode_nal_pps(GetBitContext *gb, AVCodecContext *avctx, HEVCParamSets *ps)
{
    VivePPSReader input = { .gb = gb, .avctx = avctx, .sets = ps, .bytes = get_bits_bytesize(gb, 1) };
    uint64_t status;
    bool ok = vive_hevc_pps_read((uintptr_t)&input, AVERROR_INVALIDDATA, AVERROR(ENOMEM), &status);
    av_refstruct_unref(&input.pps);
    return ok ? (int)status : AVERROR_INVALIDDATA;
}
