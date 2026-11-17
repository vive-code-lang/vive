/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native field groups. The Surface readers own the syntax and validation. */

EVC_MEMBER(base, uint64_t sps_seq_parameter_set_id, uint64_t profile_idc, uint64_t level_idc, uint64_t chroma_format_idc, uint64_t pic_width_in_luma_samples, uint64_t pic_height_in_luma_samples, uint64_t bit_depth_luma_minus8, uint64_t bit_depth_chroma_minus8)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->sps_seq_parameter_set_id = sps_seq_parameter_set_id;
    dest->profile_idc = profile_idc;
    dest->level_idc = level_idc;
    dest->chroma_format_idc = chroma_format_idc;
    dest->pic_width_in_luma_samples = pic_width_in_luma_samples;
    dest->pic_height_in_luma_samples = pic_height_in_luma_samples;
    dest->bit_depth_luma_minus8 = bit_depth_luma_minus8;
    dest->bit_depth_chroma_minus8 = bit_depth_chroma_minus8;
    return true;
}

EVC_MEMBER(partition, uint64_t sps_btt_flag, uint64_t log2_ctu_size_minus2, uint64_t log2_min_cb_size_minus2, uint64_t log2_diff_ctu_max_14_cb_size, uint64_t log2_diff_ctu_max_tt_cb_size, uint64_t log2_diff_min_cb_min_tt_cb_size_minus2)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->sps_btt_flag = sps_btt_flag;
    dest->log2_ctu_size_minus2 = log2_ctu_size_minus2;
    dest->log2_min_cb_size_minus2 = log2_min_cb_size_minus2;
    dest->log2_diff_ctu_max_14_cb_size = log2_diff_ctu_max_14_cb_size;
    dest->log2_diff_ctu_max_tt_cb_size = log2_diff_ctu_max_tt_cb_size;
    dest->log2_diff_min_cb_min_tt_cb_size_minus2 = log2_diff_min_cb_min_tt_cb_size_minus2;
    return true;
}

EVC_MEMBER(suco, uint64_t sps_suco_flag, uint64_t log2_diff_ctu_size_max_suco_cb_size, uint64_t log2_diff_max_suco_min_suco_cb_size)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->sps_suco_flag = sps_suco_flag;
    dest->log2_diff_ctu_size_max_suco_cb_size = log2_diff_ctu_size_max_suco_cb_size;
    dest->log2_diff_max_suco_min_suco_cb_size = log2_diff_max_suco_min_suco_cb_size;
    return true;
}

EVC_MEMBER(motion, uint64_t sps_admvp_flag, uint64_t sps_affine_flag, uint64_t sps_amvr_flag, uint64_t sps_dmvr_flag, uint64_t sps_mmvd_flag, uint64_t sps_hmvp_flag)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->sps_admvp_flag = sps_admvp_flag;
    dest->sps_affine_flag = sps_affine_flag;
    dest->sps_amvr_flag = sps_amvr_flag;
    dest->sps_dmvr_flag = sps_dmvr_flag;
    dest->sps_mmvd_flag = sps_mmvd_flag;
    dest->sps_hmvp_flag = sps_hmvp_flag;
    return true;
}

EVC_MEMBER(prediction, uint64_t sps_eipd_flag, uint64_t sps_ibc_flag, uint64_t log2_max_ibc_cand_size_minus2)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->sps_eipd_flag = sps_eipd_flag;
    dest->sps_ibc_flag = sps_ibc_flag;
    dest->log2_max_ibc_cand_size_minus2 = log2_max_ibc_cand_size_minus2;
    return true;
}

EVC_MEMBER(transform, uint64_t sps_cm_init_flag, uint64_t sps_adcc_flag, uint64_t sps_iqt_flag, uint64_t sps_ats_flag)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->sps_cm_init_flag = sps_cm_init_flag;
    dest->sps_adcc_flag = sps_adcc_flag;
    dest->sps_iqt_flag = sps_iqt_flag;
    dest->sps_ats_flag = sps_ats_flag;
    return true;
}

EVC_MEMBER(tools, uint64_t sps_addb_flag, uint64_t sps_alf_flag, uint64_t sps_htdf_flag, uint64_t sps_rpl_flag, uint64_t sps_pocs_flag, uint64_t sps_dquant_flag, uint64_t sps_dra_flag)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->sps_addb_flag = sps_addb_flag;
    dest->sps_alf_flag = sps_alf_flag;
    dest->sps_htdf_flag = sps_htdf_flag;
    dest->sps_rpl_flag = sps_rpl_flag;
    dest->sps_pocs_flag = sps_pocs_flag;
    dest->sps_dquant_flag = sps_dquant_flag;
    dest->sps_dra_flag = sps_dra_flag;
    return true;
}

EVC_MEMBER(order, uint64_t log2_max_pic_order_cnt_lsb_minus4, uint64_t log2_sub_gop_length, uint64_t log2_ref_pic_gap_length)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->log2_max_pic_order_cnt_lsb_minus4 = log2_max_pic_order_cnt_lsb_minus4;
    dest->log2_sub_gop_length = log2_sub_gop_length;
    dest->log2_ref_pic_gap_length = log2_ref_pic_gap_length;
    return true;
}

EVC_MEMBER(tid0, uint64_t max_num_tid0_ref_pics)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->max_num_tid0_ref_pics = max_num_tid0_ref_pics;
    return true;
}

EVC_MEMBER(buffer, uint64_t sps_max_dec_pic_buffering_minus1, uint64_t long_term_ref_pic_flag, uint64_t rpl1_same_as_rpl0_flag)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->sps_max_dec_pic_buffering_minus1 = sps_max_dec_pic_buffering_minus1;
    dest->long_term_ref_pic_flag = long_term_ref_pic_flag;
    dest->rpl1_same_as_rpl0_flag = rpl1_same_as_rpl0_flag;
    return true;
}

EVC_MEMBER(list_count, uint64_t group, uint64_t num_ref_pic_list_in_sps)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->num_ref_pic_list_in_sps[group] = num_ref_pic_list_in_sps;
    return true;
}

EVC_MEMBER(list_size, uint64_t group, uint64_t list, uint64_t ref_pic_num)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->rpls[group][list].ref_pic_num = ref_pic_num;
    return true;
}

EVC_MEMBER(reference, uint64_t group, uint64_t list, uint64_t i, uint64_t ref_pics)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->rpls[group][list].ref_pics[i] = ref_pics;
    return true;
}

EVC_MEMBER(crop, uint64_t picture_cropping_flag, uint64_t picture_crop_left_offset, uint64_t picture_crop_right_offset, uint64_t picture_crop_top_offset, uint64_t picture_crop_bottom_offset)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->picture_cropping_flag = picture_cropping_flag;
    dest->picture_crop_left_offset = picture_crop_left_offset;
    dest->picture_crop_right_offset = picture_crop_right_offset;
    dest->picture_crop_top_offset = picture_crop_top_offset;
    dest->picture_crop_bottom_offset = picture_crop_bottom_offset;
    return true;
}

EVC_MEMBER(qp_flags, uint64_t chroma_qp_table_present_flag, uint64_t same_qp_table_for_chroma, uint64_t global_offset_flag)
{
    ChromaQpTable *dest = &evc_sps(job)->chroma_qp_table_struct;
    dest->chroma_qp_table_present_flag = chroma_qp_table_present_flag;
    dest->same_qp_table_for_chroma = same_qp_table_for_chroma;
    dest->global_offset_flag = global_offset_flag;
    return true;
}

EVC_MEMBER(qp_count, uint64_t group, uint64_t num_points_in_qp_table_minus1)
{
    ChromaQpTable *dest = &evc_sps(job)->chroma_qp_table_struct;
    dest->num_points_in_qp_table_minus1[group] = num_points_in_qp_table_minus1;
    return true;
}

EVC_MEMBER(qp_point, uint64_t group, uint64_t i, uint64_t delta_qp_in_val_minus1, uint64_t delta_qp_out_val)
{
    ChromaQpTable *dest = &evc_sps(job)->chroma_qp_table_struct;
    dest->delta_qp_in_val_minus1[group][i] = delta_qp_in_val_minus1;
    dest->delta_qp_out_val[group][i] = delta_qp_out_val;
    return true;
}

EVC_MEMBER(vui_present, uint64_t vui_parameters_present_flag)
{
    EVCParserSPS *dest = evc_sps(job);
    dest->vui_parameters_present_flag = vui_parameters_present_flag;
    return true;
}

EVC_MEMBER(aspect, uint64_t aspect_ratio_info_present_flag, uint64_t aspect_ratio_idc, uint64_t sar_width, uint64_t sar_height)
{
    VUIParameters *dest = &evc_sps(job)->vui_parameters;
    dest->aspect_ratio_info_present_flag = aspect_ratio_info_present_flag;
    dest->aspect_ratio_idc = aspect_ratio_idc;
    dest->sar_width = sar_width;
    dest->sar_height = sar_height;
    return true;
}

EVC_MEMBER(overscan, uint64_t overscan_info_present_flag, uint64_t overscan_appropriate_flag)
{
    VUIParameters *dest = &evc_sps(job)->vui_parameters;
    dest->overscan_info_present_flag = overscan_info_present_flag;
    dest->overscan_appropriate_flag = overscan_appropriate_flag;
    return true;
}

EVC_MEMBER(signal, uint64_t video_signal_type_present_flag, uint64_t video_format, uint64_t video_full_range_flag, uint64_t colour_description_present_flag, uint64_t colour_primaries, uint64_t transfer_characteristics, uint64_t matrix_coefficients)
{
    VUIParameters *dest = &evc_sps(job)->vui_parameters;
    dest->video_signal_type_present_flag = video_signal_type_present_flag;
    dest->video_format = video_format;
    dest->video_full_range_flag = video_full_range_flag;
    dest->colour_description_present_flag = colour_description_present_flag;
    dest->colour_primaries = colour_primaries;
    dest->transfer_characteristics = transfer_characteristics;
    dest->matrix_coefficients = matrix_coefficients;
    return true;
}

EVC_MEMBER(chroma_loc, uint64_t chroma_loc_info_present_flag, uint64_t chroma_sample_loc_type_top_field, uint64_t chroma_sample_loc_type_bottom_field)
{
    VUIParameters *dest = &evc_sps(job)->vui_parameters;
    dest->chroma_loc_info_present_flag = chroma_loc_info_present_flag;
    dest->chroma_sample_loc_type_top_field = chroma_sample_loc_type_top_field;
    dest->chroma_sample_loc_type_bottom_field = chroma_sample_loc_type_bottom_field;
    return true;
}

EVC_MEMBER(timing, uint64_t neutral_chroma_indication_flag, uint64_t field_seq_flag, uint64_t timing_info_present_flag, uint64_t num_units_in_tick, uint64_t time_scale, uint64_t fixed_pic_rate_flag)
{
    VUIParameters *dest = &evc_sps(job)->vui_parameters;
    dest->neutral_chroma_indication_flag = neutral_chroma_indication_flag;
    dest->field_seq_flag = field_seq_flag;
    dest->timing_info_present_flag = timing_info_present_flag;
    dest->num_units_in_tick = num_units_in_tick;
    dest->time_scale = time_scale;
    dest->fixed_pic_rate_flag = fixed_pic_rate_flag;
    return true;
}

EVC_MEMBER(delays, uint64_t nal_hrd_parameters_present_flag, uint64_t vcl_hrd_parameters_present_flag, uint64_t low_delay_hrd_flag)
{
    VUIParameters *dest = &evc_sps(job)->vui_parameters;
    dest->nal_hrd_parameters_present_flag = nal_hrd_parameters_present_flag;
    dest->vcl_hrd_parameters_present_flag = vcl_hrd_parameters_present_flag;
    dest->low_delay_hrd_flag = low_delay_hrd_flag;
    return true;
}

EVC_MEMBER(pic_struct, uint64_t pic_struct_present_flag)
{
    VUIParameters *dest = &evc_sps(job)->vui_parameters;
    dest->pic_struct_present_flag = pic_struct_present_flag;
    return true;
}

EVC_MEMBER(restriction, uint64_t bitstream_restriction_flag, uint64_t motion_vectors_over_pic_boundaries_flag, uint64_t max_bytes_per_pic_denom, uint64_t max_bits_per_mb_denom, uint64_t log2_max_mv_length_horizontal, uint64_t log2_max_mv_length_vertical, uint64_t num_reorder_pics, uint64_t max_dec_pic_buffering)
{
    VUIParameters *dest = &evc_sps(job)->vui_parameters;
    dest->bitstream_restriction_flag = bitstream_restriction_flag;
    dest->motion_vectors_over_pic_boundaries_flag = motion_vectors_over_pic_boundaries_flag;
    dest->max_bytes_per_pic_denom = max_bytes_per_pic_denom;
    dest->max_bits_per_mb_denom = max_bits_per_mb_denom;
    dest->log2_max_mv_length_horizontal = log2_max_mv_length_horizontal;
    dest->log2_max_mv_length_vertical = log2_max_mv_length_vertical;
    dest->num_reorder_pics = num_reorder_pics;
    dest->max_dec_pic_buffering = max_dec_pic_buffering;
    return true;
}

EVC_MEMBER(cpb_header, uint64_t cpb_cnt_minus1, uint64_t bit_rate_scale, uint64_t cpb_size_scale)
{
    HRDParameters *dest = &evc_sps(job)->vui_parameters.hrd_parameters;
    dest->cpb_cnt_minus1 = cpb_cnt_minus1;
    dest->bit_rate_scale = bit_rate_scale;
    dest->cpb_size_scale = cpb_size_scale;
    return true;
}

EVC_MEMBER(cpb_item, uint64_t i, uint64_t bit_rate_value_minus1, uint64_t cpb_size_value_minus1, uint64_t cbr_flag)
{
    HRDParameters *dest = &evc_sps(job)->vui_parameters.hrd_parameters;
    dest->bit_rate_value_minus1[i] = bit_rate_value_minus1;
    dest->cpb_size_value_minus1[i] = cpb_size_value_minus1;
    dest->cbr_flag[i] = cbr_flag;
    return true;
}

EVC_MEMBER(cpb_delay, uint64_t initial_cpb_removal_delay_length_minus1, uint64_t cpb_removal_delay_length_minus1, uint64_t time_offset_length)
{
    HRDParameters *dest = &evc_sps(job)->vui_parameters.hrd_parameters;
    dest->initial_cpb_removal_delay_length_minus1 = initial_cpb_removal_delay_length_minus1;
    dest->cpb_removal_delay_length_minus1 = cpb_removal_delay_length_minus1;
    dest->time_offset_length = time_offset_length;
    return true;
}

EVC_MEMBER(pps_base, uint64_t pps_pic_parameter_set_id, uint64_t pps_seq_parameter_set_id, uint64_t num_ref_idx_default_active_minus10, uint64_t num_ref_idx_default_active_minus11, uint64_t additional_lt_poc_lsb_len, uint64_t rpl1_idx_present_flag, uint64_t single_tile_in_pic_flag)
{
    EVCParserPPS *dest = evc_pps(job);
    dest->pps_pic_parameter_set_id = pps_pic_parameter_set_id;
    dest->pps_seq_parameter_set_id = pps_seq_parameter_set_id;
    dest->num_ref_idx_default_active_minus1[0] = num_ref_idx_default_active_minus10;
    dest->num_ref_idx_default_active_minus1[1] = num_ref_idx_default_active_minus11;
    dest->additional_lt_poc_lsb_len = additional_lt_poc_lsb_len;
    dest->rpl1_idx_present_flag = rpl1_idx_present_flag;
    dest->single_tile_in_pic_flag = single_tile_in_pic_flag;
    return true;
}

EVC_MEMBER(tile_grid, uint64_t num_tile_columns_minus1, uint64_t num_tile_rows_minus1, uint64_t uniform_tile_spacing_flag)
{
    EVCParserPPS *dest = evc_pps(job);
    dest->num_tile_columns_minus1 = num_tile_columns_minus1;
    dest->num_tile_rows_minus1 = num_tile_rows_minus1;
    dest->uniform_tile_spacing_flag = uniform_tile_spacing_flag;
    return true;
}

EVC_MEMBER(column, uint64_t i, uint64_t tile_column_width_minus1)
{
    EVCParserPPS *dest = evc_pps(job);
    dest->tile_column_width_minus1[i] = tile_column_width_minus1;
    return true;
}

EVC_MEMBER(row, uint64_t i, uint64_t tile_row_height_minus1)
{
    EVCParserPPS *dest = evc_pps(job);
    dest->tile_row_height_minus1[i] = tile_row_height_minus1;
    return true;
}

EVC_MEMBER(tile_filter, uint64_t loop_filter_across_tiles_enabled_flag, uint64_t tile_offset_len_minus1)
{
    EVCParserPPS *dest = evc_pps(job);
    dest->loop_filter_across_tiles_enabled_flag = loop_filter_across_tiles_enabled_flag;
    dest->tile_offset_len_minus1 = tile_offset_len_minus1;
    return true;
}

EVC_MEMBER(tile_format, uint64_t tile_id_len_minus1, uint64_t explicit_tile_id_flag)
{
    EVCParserPPS *dest = evc_pps(job);
    dest->tile_id_len_minus1 = tile_id_len_minus1;
    dest->explicit_tile_id_flag = explicit_tile_id_flag;
    return true;
}

EVC_MEMBER(tile_id, uint64_t y, uint64_t x, uint64_t tile_id_val)
{
    EVCParserPPS *dest = evc_pps(job);
    dest->tile_id_val[y][x] = tile_id_val;
    return true;
}

EVC_MEMBER(pps_tools, uint64_t pic_dra_enabled_flag, uint64_t pic_dra_aps_id, uint64_t arbitrary_slice_present_flag, uint64_t constrained_intra_pred_flag, uint64_t cu_qp_delta_enabled_flag, uint64_t log2_cu_qp_delta_area_minus6)
{
    EVCParserPPS *dest = evc_pps(job);
    dest->pic_dra_enabled_flag = pic_dra_enabled_flag;
    dest->pic_dra_aps_id = pic_dra_aps_id;
    dest->arbitrary_slice_present_flag = arbitrary_slice_present_flag;
    dest->constrained_intra_pred_flag = constrained_intra_pred_flag;
    dest->cu_qp_delta_enabled_flag = cu_qp_delta_enabled_flag;
    dest->log2_cu_qp_delta_area_minus6 = log2_cu_qp_delta_area_minus6;
    return true;
}
