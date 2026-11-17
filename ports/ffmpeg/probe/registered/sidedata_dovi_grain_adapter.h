/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_side_dovi_parts(uint64_t data, uint64_t *hdr, uint64_t *mapping, uint64_t *color)
{
    const AVDOVIMetadata *p = (const AVDOVIMetadata *)(uintptr_t)data;
    *hdr = (uintptr_t)av_dovi_get_header(p);
    *mapping = (uintptr_t)av_dovi_get_mapping(p);
    *color = (uintptr_t)av_dovi_get_color(p);
    return true;
}

bool ff_vive_side_dovi_version(uint64_t data, uint64_t *rpu_type, uint64_t *rpu_format, uint64_t *vdr_rpu_profile, uint64_t *vdr_rpu_level, uint64_t *chroma_resampling_explicit_filter_flag)
{
    const AVDOVIRpuDataHeader *p = (const AVDOVIRpuDataHeader *)(uintptr_t)data;
    *rpu_type = p->rpu_type;
    *rpu_format = p->rpu_format;
    *vdr_rpu_profile = p->vdr_rpu_profile;
    *vdr_rpu_level = p->vdr_rpu_level;
    *chroma_resampling_explicit_filter_flag = p->chroma_resampling_explicit_filter_flag;
    return true;
}

bool ff_vive_side_dovi_coefficients(uint64_t data, uint64_t *coef_data_type, uint64_t *coef_log2_denom, uint64_t *vdr_rpu_normalized_idc, uint64_t *bl_video_full_range_flag)
{
    const AVDOVIRpuDataHeader *p = (const AVDOVIRpuDataHeader *)(uintptr_t)data;
    *coef_data_type = p->coef_data_type;
    *coef_log2_denom = p->coef_log2_denom;
    *vdr_rpu_normalized_idc = p->vdr_rpu_normalized_idc;
    *bl_video_full_range_flag = p->bl_video_full_range_flag;
    return true;
}

bool ff_vive_side_dovi_depths(uint64_t data, uint64_t *bl_bit_depth, uint64_t *el_bit_depth, uint64_t *vdr_bit_depth, uint64_t *spatial_resampling_filter_flag, uint64_t *el_spatial_resampling_filter_flag, uint64_t *disable_residual_flag)
{
    const AVDOVIRpuDataHeader *p = (const AVDOVIRpuDataHeader *)(uintptr_t)data;
    *bl_bit_depth = p->bl_bit_depth;
    *el_bit_depth = p->el_bit_depth;
    *vdr_bit_depth = p->vdr_bit_depth;
    *spatial_resampling_filter_flag = p->spatial_resampling_filter_flag;
    *el_spatial_resampling_filter_flag = p->el_spatial_resampling_filter_flag;
    *disable_residual_flag = p->disable_residual_flag;
    return true;
}

bool ff_vive_side_dovi_map(uint64_t data, uint64_t *vdr_rpu_id, uint64_t *mapping_color_space, uint64_t *mapping_chroma_format_idc, uint64_t *nlq_method_idc)
{
    const AVDOVIDataMapping *p = (const AVDOVIDataMapping *)(uintptr_t)data;
    *vdr_rpu_id = p->vdr_rpu_id;
    *mapping_color_space = p->mapping_color_space;
    *mapping_chroma_format_idc = p->mapping_chroma_format_idc;
    *nlq_method_idc = p->nlq_method_idc;
    return true;
}

bool ff_vive_side_dovi_partitions(uint64_t data, uint64_t *num_x_partitions, uint64_t *num_y_partitions)
{
    const AVDOVIDataMapping *p = (const AVDOVIDataMapping *)(uintptr_t)data;
    *num_x_partitions = p->num_x_partitions;
    *num_y_partitions = p->num_y_partitions;
    return true;
}

bool ff_vive_side_dovi_curve(uint64_t data, uint64_t c, uint64_t *curve, uint64_t *nlq)
{
    const AVDOVIDataMapping *p = (const AVDOVIDataMapping *)(uintptr_t)data;
    *curve = (uintptr_t)&p->curves[c];
    *nlq = (uintptr_t)&p->nlq[c];
    return true;
}

bool ff_vive_side_dovi_pivots(uint64_t data, uint64_t *num_pivots, uint64_t *pivots)
{
    const AVDOVIReshapingCurve *p = (const AVDOVIReshapingCurve *)(uintptr_t)data;
    *num_pivots = p->num_pivots;
    *pivots = (uintptr_t)p->pivots;
    return true;
}

bool ff_vive_side_dovi_piece(uint64_t data, uint64_t i, uint64_t *method)
{
    const AVDOVIReshapingCurve *p = (const AVDOVIReshapingCurve *)(uintptr_t)data;
    *method = p->mapping_idc[i];
    return true;
}

bool ff_vive_side_dovi_poly(uint64_t data, uint64_t i, uint64_t *order, uint64_t *coef)
{
    const AVDOVIReshapingCurve *p = (const AVDOVIReshapingCurve *)(uintptr_t)data;
    *order = p->poly_order[i];
    *coef = (uintptr_t)p->poly_coef[i];
    return true;
}

bool ff_vive_side_dovi_mmr(uint64_t data, uint64_t i, uint64_t *order, uint64_t *constant, uint64_t *coef)
{
    const AVDOVIReshapingCurve *p = (const AVDOVIReshapingCurve *)(uintptr_t)data;
    *order = p->mmr_order[i];
    *constant = p->mmr_constant[i];
    *coef = (uintptr_t)p->mmr_coef[i];
    return true;
}

bool ff_vive_side_dovi_nlq(uint64_t data, uint64_t *nlq_offset, uint64_t *vdr_in_max)
{
    const AVDOVINLQParams *p = (const AVDOVINLQParams *)(uintptr_t)data;
    *nlq_offset = p->nlq_offset;
    *vdr_in_max = p->vdr_in_max;
    return true;
}

bool ff_vive_side_dovi_deadzone(uint64_t data, uint64_t *linear_deadzone_slope, uint64_t *linear_deadzone_threshold)
{
    const AVDOVINLQParams *p = (const AVDOVINLQParams *)(uintptr_t)data;
    *linear_deadzone_slope = p->linear_deadzone_slope;
    *linear_deadzone_threshold = p->linear_deadzone_threshold;
    return true;
}

bool ff_vive_side_dovi_color_id(uint64_t data, uint64_t *dm_metadata_id, uint64_t *scene_refresh_flag)
{
    const AVDOVIColorMetadata *p = (const AVDOVIColorMetadata *)(uintptr_t)data;
    *dm_metadata_id = p->dm_metadata_id;
    *scene_refresh_flag = p->scene_refresh_flag;
    return true;
}

bool ff_vive_side_dovi_matrices(uint64_t data, uint64_t *ycc_to_rgb_matrix, uint64_t *ycc_to_rgb_matrix_size, uint64_t *ycc_to_rgb_offset, uint64_t *ycc_to_rgb_offset_size, uint64_t *rgb_to_lms_matrix, uint64_t *rgb_to_lms_matrix_size)
{
    const AVDOVIColorMetadata *p = (const AVDOVIColorMetadata *)(uintptr_t)data;
    *ycc_to_rgb_matrix = (uintptr_t)p->ycc_to_rgb_matrix;
    *ycc_to_rgb_matrix_size = FF_ARRAY_ELEMS(p->ycc_to_rgb_matrix);
    *ycc_to_rgb_offset = (uintptr_t)p->ycc_to_rgb_offset;
    *ycc_to_rgb_offset_size = FF_ARRAY_ELEMS(p->ycc_to_rgb_offset);
    *rgb_to_lms_matrix = (uintptr_t)p->rgb_to_lms_matrix;
    *rgb_to_lms_matrix_size = FF_ARRAY_ELEMS(p->rgb_to_lms_matrix);
    return true;
}

bool ff_vive_side_dovi_transfer(uint64_t data, uint64_t *signal_eotf, uint64_t *signal_eotf_param0, uint64_t *signal_eotf_param1, uint64_t *signal_eotf_param2, uint64_t *signal_bit_depth)
{
    const AVDOVIColorMetadata *p = (const AVDOVIColorMetadata *)(uintptr_t)data;
    *signal_eotf = p->signal_eotf;
    *signal_eotf_param0 = p->signal_eotf_param0;
    *signal_eotf_param1 = p->signal_eotf_param1;
    *signal_eotf_param2 = p->signal_eotf_param2;
    *signal_bit_depth = p->signal_bit_depth;
    return true;
}

bool ff_vive_side_dovi_signal(uint64_t data, uint64_t *signal_color_space, uint64_t *signal_chroma_format, uint64_t *signal_full_range_flag, uint64_t *source_min_pq, uint64_t *source_max_pq, uint64_t *source_diagonal)
{
    const AVDOVIColorMetadata *p = (const AVDOVIColorMetadata *)(uintptr_t)data;
    *signal_color_space = p->signal_color_space;
    *signal_chroma_format = p->signal_chroma_format;
    *signal_full_range_flag = p->signal_full_range_flag;
    *source_min_pq = p->source_min_pq;
    *source_max_pq = p->source_max_pq;
    *source_diagonal = p->source_diagonal;
    return true;
}

bool ff_vive_side_grain_type(uint64_t data, uint64_t *kind)
{
    const AVFilmGrainParams *p = (const AVFilmGrainParams *)(uintptr_t)data;
    *kind = p->type;
    return true;
}

bool ff_vive_side_grain_seed(uint64_t data, uint64_t *seed)
{
    const AVFilmGrainParams *p = (const AVFilmGrainParams *)(uintptr_t)data;
    *seed = p->seed;
    return true;
}

bool ff_vive_side_grain_shape(uint64_t data, uint64_t *width, uint64_t *height, uint64_t *subsampling_x, uint64_t *subsampling_y)
{
    const AVFilmGrainParams *p = (const AVFilmGrainParams *)(uintptr_t)data;
    *width = p->width;
    *height = p->height;
    *subsampling_x = p->subsampling_x;
    *subsampling_y = p->subsampling_y;
    return true;
}

bool ff_vive_side_grain_colors(uint64_t data, uint64_t *range, uint64_t *prim, uint64_t *trc, uint64_t *space)
{
    const AVFilmGrainParams *p = (const AVFilmGrainParams *)(uintptr_t)data;
    *range = (uintptr_t)(av_color_range_name(p->color_range));
    *prim = (uintptr_t)(av_color_primaries_name(p->color_primaries));
    *trc = (uintptr_t)(av_color_transfer_name(p->color_trc));
    *space = (uintptr_t)(av_color_space_name(p->color_space));
    return true;
}

bool ff_vive_side_grain_channels(uint64_t data, uint64_t *bit_depth_luma, uint64_t *bit_depth_chroma)
{
    const AVFilmGrainParams *p = (const AVFilmGrainParams *)(uintptr_t)data;
    *bit_depth_luma = p->bit_depth_luma;
    *bit_depth_chroma = p->bit_depth_chroma;
    return true;
}

bool ff_vive_side_grain_aom(uint64_t data, uint64_t *aom)
{
    const AVFilmGrainParams *p = (const AVFilmGrainParams *)(uintptr_t)data;
    *aom = (uintptr_t)&p->codec.aom;
    return true;
}

bool ff_vive_side_grain_aom_header(uint64_t data, uint64_t *chroma_scaling_from_luma, uint64_t *scaling_shift, uint64_t *ar_coeff_lag, uint64_t *ar_coeff_shift, uint64_t *grain_scale_shift, uint64_t *overlap_flag, uint64_t *limit_output_range)
{
    const AVFilmGrainAOMParams *p = (const AVFilmGrainAOMParams *)(uintptr_t)data;
    *chroma_scaling_from_luma = p->chroma_scaling_from_luma;
    *scaling_shift = p->scaling_shift;
    *ar_coeff_lag = p->ar_coeff_lag;
    *ar_coeff_shift = p->ar_coeff_shift;
    *grain_scale_shift = p->grain_scale_shift;
    *overlap_flag = p->overlap_flag;
    *limit_output_range = p->limit_output_range;
    return true;
}

bool ff_vive_side_grain_aom_luma(uint64_t data, uint64_t *num_y_points, uint64_t *y_points, uint64_t *ar_coeffs_y)
{
    const AVFilmGrainAOMParams *p = (const AVFilmGrainAOMParams *)(uintptr_t)data;
    *num_y_points = p->num_y_points;
    *y_points = (uintptr_t)p->y_points;
    *ar_coeffs_y = (uintptr_t)p->ar_coeffs_y;
    return true;
}

bool ff_vive_side_grain_aom_chroma(uint64_t data, uint64_t uv, uint64_t *uv_count, uint64_t *uv_points, uint64_t *ar_coeffs_uv)
{
    const AVFilmGrainAOMParams *p = (const AVFilmGrainAOMParams *)(uintptr_t)data;
    *uv_count = p->num_uv_points[uv];
    *uv_points = (uintptr_t)p->uv_points[uv];
    *ar_coeffs_uv = (uintptr_t)p->ar_coeffs_uv[uv];
    return true;
}

bool ff_vive_side_grain_aom_chroma_values(uint64_t data, uint64_t uv, uint64_t *uv_mult, uint64_t *uv_mult_luma, uint64_t *uv_offset)
{
    const AVFilmGrainAOMParams *p = (const AVFilmGrainAOMParams *)(uintptr_t)data;
    *uv_mult = p->uv_mult[uv];
    *uv_mult_luma = p->uv_mult_luma[uv];
    *uv_offset = p->uv_offset[uv];
    return true;
}

bool ff_vive_side_grain_h274(uint64_t data, uint64_t *h274)
{
    const AVFilmGrainParams *p = (const AVFilmGrainParams *)(uintptr_t)data;
    *h274 = (uintptr_t)&p->codec.h274;
    return true;
}

bool ff_vive_side_grain_h274_header(uint64_t data, uint64_t *model_id, uint64_t *blending_mode_id, uint64_t *log2_scale_factor)
{
    const AVFilmGrainH274Params *p = (const AVFilmGrainH274Params *)(uintptr_t)data;
    *model_id = p->model_id;
    *blending_mode_id = p->blending_mode_id;
    *log2_scale_factor = p->log2_scale_factor;
    return true;
}

bool ff_vive_side_grain_h274_channel(uint64_t data, uint64_t c, uint64_t *present, uint64_t *num_intervals, uint64_t *num_values)
{
    const AVFilmGrainH274Params *p = (const AVFilmGrainH274Params *)(uintptr_t)data;
    *present = p->component_model_present[c];
    *num_intervals = p->num_intensity_intervals[c];
    *num_values = p->num_model_values[c];
    return true;
}

bool ff_vive_side_grain_h274_interval(uint64_t data, uint64_t c, uint64_t i, uint64_t *intensity_interval_lower_bound, uint64_t *intensity_interval_upper_bound)
{
    const AVFilmGrainH274Params *p = (const AVFilmGrainH274Params *)(uintptr_t)data;
    *intensity_interval_lower_bound = p->intensity_interval_lower_bound[c][i];
    *intensity_interval_upper_bound = p->intensity_interval_upper_bound[c][i];
    return true;
}

bool ff_vive_side_grain_h274_values(uint64_t data, uint64_t c, uint64_t i, uint64_t *values)
{
    const AVFilmGrainH274Params *p = (const AVFilmGrainH274Params *)(uintptr_t)data;
    *values = (uintptr_t)p->comp_model_value[c][i];
    return true;
}
