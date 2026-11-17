/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFPROBE_VIVE_SIDEDATA_API_H
#define FFPROBE_VIVE_SIDEDATA_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ffprobe_side_packet(uint64_t job, uint64_t out, uint64_t side, uint64_t data,
                              const uint8_t *bytes, size_t size, uint64_t kind, uint64_t name, uint64_t dump);
bool vive_ffprobe_side_frames(uint64_t job, uint64_t out, uint64_t frame, uint64_t count);

bool ff_vive_side_ambient(uint64_t data, uint64_t *ambient_illuminancen, uint64_t *ambient_illuminanced, uint64_t *ambient_light_xn, uint64_t *ambient_light_xd, uint64_t *ambient_light_yn, uint64_t *ambient_light_yd);
bool ff_vive_side_append(uint64_t job, const uint8_t *chars, size_t size);
bool ff_vive_side_append_int(uint64_t job, uint64_t value);
bool ff_vive_side_append_matrix_int(uint64_t job, uint64_t value);
bool ff_vive_side_append_offset(uint64_t job, uint64_t value);
bool ff_vive_side_append_ratio(uint64_t job, uint64_t n, uint64_t d);
bool ff_vive_side_append_uint(uint64_t job, uint64_t value);
bool ff_vive_side_bounds(uint64_t job, uint64_t data, uint64_t *left, uint64_t *top, uint64_t *right, uint64_t *bottom);
bool ff_vive_side_clear(uint64_t job);
bool ff_vive_side_cpb(uint64_t data, uint64_t *max_bitrate, uint64_t *min_bitrate, uint64_t *avg_bitrate, uint64_t *buffer_size, uint64_t *vbv_delay);
bool ff_vive_side_dovi_coefficients(uint64_t data, uint64_t *coef_data_type, uint64_t *coef_log2_denom, uint64_t *vdr_rpu_normalized_idc, uint64_t *bl_video_full_range_flag);
bool ff_vive_side_dovi_color_id(uint64_t data, uint64_t *dm_metadata_id, uint64_t *scene_refresh_flag);
bool ff_vive_side_dovi_compression(uint64_t data, uint64_t *dv_md_compression);
bool ff_vive_side_dovi_config(uint64_t data, uint64_t *dv_version_major, uint64_t *dv_version_minor, uint64_t *dv_profile, uint64_t *dv_level, uint64_t *rpu_present_flag, uint64_t *el_present_flag, uint64_t *bl_present_flag, uint64_t *dv_bl_signal_compatibility_id);
bool ff_vive_side_dovi_curve(uint64_t data, uint64_t c, uint64_t *curve, uint64_t *nlq);
bool ff_vive_side_dovi_deadzone(uint64_t data, uint64_t *linear_deadzone_slope, uint64_t *linear_deadzone_threshold);
bool ff_vive_side_dovi_depths(uint64_t data, uint64_t *bl_bit_depth, uint64_t *el_bit_depth, uint64_t *vdr_bit_depth, uint64_t *spatial_resampling_filter_flag, uint64_t *el_spatial_resampling_filter_flag, uint64_t *disable_residual_flag);
bool ff_vive_side_dovi_map(uint64_t data, uint64_t *vdr_rpu_id, uint64_t *mapping_color_space, uint64_t *mapping_chroma_format_idc, uint64_t *nlq_method_idc);
bool ff_vive_side_dovi_matrices(uint64_t data, uint64_t *ycc_to_rgb_matrix, uint64_t *ycc_to_rgb_matrix_size, uint64_t *ycc_to_rgb_offset, uint64_t *ycc_to_rgb_offset_size, uint64_t *rgb_to_lms_matrix, uint64_t *rgb_to_lms_matrix_size);
bool ff_vive_side_dovi_mmr(uint64_t data, uint64_t i, uint64_t *order, uint64_t *constant, uint64_t *coef);
bool ff_vive_side_dovi_nlq(uint64_t data, uint64_t *nlq_offset, uint64_t *vdr_in_max);
bool ff_vive_side_dovi_partitions(uint64_t data, uint64_t *num_x_partitions, uint64_t *num_y_partitions);
bool ff_vive_side_dovi_parts(uint64_t data, uint64_t *hdr, uint64_t *mapping, uint64_t *color);
bool ff_vive_side_dovi_piece(uint64_t data, uint64_t i, uint64_t *method);
bool ff_vive_side_dovi_pivots(uint64_t data, uint64_t *num_pivots, uint64_t *pivots);
bool ff_vive_side_dovi_poly(uint64_t data, uint64_t i, uint64_t *order, uint64_t *coef);
bool ff_vive_side_dovi_signal(uint64_t data, uint64_t *signal_color_space, uint64_t *signal_chroma_format, uint64_t *signal_full_range_flag, uint64_t *source_min_pq, uint64_t *source_max_pq, uint64_t *source_diagonal);
bool ff_vive_side_dovi_transfer(uint64_t data, uint64_t *signal_eotf, uint64_t *signal_eotf_param0, uint64_t *signal_eotf_param1, uint64_t *signal_eotf_param2, uint64_t *signal_bit_depth);
bool ff_vive_side_dovi_version(uint64_t data, uint64_t *rpu_type, uint64_t *rpu_format, uint64_t *vdr_rpu_profile, uint64_t *vdr_rpu_level, uint64_t *chroma_resampling_explicit_filter_flag);
bool ff_vive_side_dump(uint64_t out, const uint8_t *key, size_t n, const uint8_t *bytes, size_t size);
bool ff_vive_side_end(uint64_t job);
bool ff_vive_side_frame_data(uint64_t frame, uint64_t i, uint64_t *side, uint64_t *data,
                             uint64_t *size, uint64_t *kind, uint64_t *name);
bool ff_vive_side_grain_aom(uint64_t data, uint64_t *aom);
bool ff_vive_side_grain_aom_chroma(uint64_t data, uint64_t uv, uint64_t *uv_count, uint64_t *uv_points, uint64_t *ar_coeffs_uv);
bool ff_vive_side_grain_aom_chroma_values(uint64_t data, uint64_t uv, uint64_t *uv_mult, uint64_t *uv_mult_luma, uint64_t *uv_offset);
bool ff_vive_side_grain_aom_header(uint64_t data, uint64_t *chroma_scaling_from_luma, uint64_t *scaling_shift, uint64_t *ar_coeff_lag, uint64_t *ar_coeff_shift, uint64_t *grain_scale_shift, uint64_t *overlap_flag, uint64_t *limit_output_range);
bool ff_vive_side_grain_aom_luma(uint64_t data, uint64_t *num_y_points, uint64_t *y_points, uint64_t *ar_coeffs_y);
bool ff_vive_side_grain_channels(uint64_t data, uint64_t *bit_depth_luma, uint64_t *bit_depth_chroma);
bool ff_vive_side_grain_colors(uint64_t data, uint64_t *range, uint64_t *prim, uint64_t *trc, uint64_t *space);
bool ff_vive_side_grain_h274(uint64_t data, uint64_t *h274);
bool ff_vive_side_grain_h274_channel(uint64_t data, uint64_t c, uint64_t *present, uint64_t *num_intervals, uint64_t *num_values);
bool ff_vive_side_grain_h274_header(uint64_t data, uint64_t *model_id, uint64_t *blending_mode_id, uint64_t *log2_scale_factor);
bool ff_vive_side_grain_h274_interval(uint64_t data, uint64_t c, uint64_t i, uint64_t *intensity_interval_lower_bound, uint64_t *intensity_interval_upper_bound);
bool ff_vive_side_grain_h274_values(uint64_t data, uint64_t c, uint64_t i, uint64_t *values);
bool ff_vive_side_grain_seed(uint64_t data, uint64_t *seed);
bool ff_vive_side_grain_shape(uint64_t data, uint64_t *width, uint64_t *height, uint64_t *subsampling_x, uint64_t *subsampling_y);
bool ff_vive_side_grain_type(uint64_t data, uint64_t *kind);
bool ff_vive_side_hash(uint64_t out, const uint8_t *key, size_t n, const uint8_t *bytes, size_t size);
bool ff_vive_side_hdr10_anchor(uint64_t data, uint64_t j, uint64_t *anchorn, uint64_t *anchord);
bool ff_vive_side_hdr10_bright(uint64_t data, uint64_t *fraction_bright_pixelsn, uint64_t *fraction_bright_pixelsd);
bool ff_vive_side_hdr10_corners(uint64_t data, uint64_t *window_upper_left_corner_xn, uint64_t *window_upper_left_corner_xd, uint64_t *window_upper_left_corner_yn, uint64_t *window_upper_left_corner_yd, uint64_t *window_lower_right_corner_xn, uint64_t *window_lower_right_corner_xd, uint64_t *window_lower_right_corner_yn, uint64_t *window_lower_right_corner_yd);
bool ff_vive_side_hdr10_distribution(uint64_t data, uint64_t *average_maxrgbn, uint64_t *average_maxrgbd, uint64_t *num_distribution_maxrgb_percentiles);
bool ff_vive_side_hdr10_ellipse(uint64_t data, uint64_t *center_of_ellipse_x, uint64_t *center_of_ellipse_y, uint64_t *rotation_angle, uint64_t *semimajor_axis_internal_ellipse, uint64_t *semimajor_axis_external_ellipse, uint64_t *semiminor_axis_external_ellipse, uint64_t *overlap_process_option);
bool ff_vive_side_hdr10_head(uint64_t data, uint64_t *application_version, uint64_t *num_windows);
bool ff_vive_side_hdr10_knee(uint64_t data, uint64_t *knee_point_xn, uint64_t *knee_point_xd, uint64_t *knee_point_yn, uint64_t *knee_point_yd, uint64_t *num_bezier_curve_anchors);
bool ff_vive_side_hdr10_mapping(uint64_t data, uint64_t *tone_mapping_flag, uint64_t *color_saturation_mapping_flag);
bool ff_vive_side_hdr10_master_flag(uint64_t data, uint64_t *has_master);
bool ff_vive_side_hdr10_master_peak(uint64_t data, uint64_t r, uint64_t c, uint64_t *luminancen, uint64_t *luminanced);
bool ff_vive_side_hdr10_master_size(uint64_t data, uint64_t *rows, uint64_t *cols);
bool ff_vive_side_hdr10_maxscl(uint64_t data, uint64_t j, uint64_t *maximumn, uint64_t *maximumd);
bool ff_vive_side_hdr10_percentile(uint64_t data, uint64_t j, uint64_t *percent, uint64_t *valuen, uint64_t *valued);
bool ff_vive_side_hdr10_target(uint64_t data, uint64_t *targeted_system_display_maximum_luminancen, uint64_t *targeted_system_display_maximum_luminanced);
bool ff_vive_side_hdr10_target_flag(uint64_t data, uint64_t *has_target);
bool ff_vive_side_hdr10_target_peak(uint64_t data, uint64_t r, uint64_t c, uint64_t *luminancen, uint64_t *luminanced);
bool ff_vive_side_hdr10_target_size(uint64_t data, uint64_t *rows, uint64_t *cols);
bool ff_vive_side_hdr10_weight(uint64_t data, uint64_t *color_saturation_weightn, uint64_t *color_saturation_weightd);
bool ff_vive_side_hdr10_window(uint64_t data, uint64_t i, uint64_t *window);
bool ff_vive_side_icc(uint64_t side, uint64_t *key, uint64_t *value);
bool ff_vive_side_integer_at(uint64_t base, uint64_t index, uint64_t width, uint64_t sign, uint64_t *out);
bool ff_vive_side_label(uint64_t job, uint64_t role, const uint8_t *label, size_t size);
bool ff_vive_side_light_level(uint64_t data, uint64_t *max_content, uint64_t *max_average);
bool ff_vive_side_literal_pair(uint64_t out, uint64_t key, uint64_t value);
bool ff_vive_side_master_flags(uint64_t data, uint64_t *has_primaries, uint64_t *has_luminance);
bool ff_vive_side_master_luminance(uint64_t data, uint64_t *min_luminancen, uint64_t *min_luminanced, uint64_t *max_luminancen, uint64_t *max_luminanced);
bool ff_vive_side_master_primaries(uint64_t data, uint64_t *redxn, uint64_t *redxd, uint64_t *redyn, uint64_t *redyd, uint64_t *greenxn, uint64_t *greenxd, uint64_t *greenyn, uint64_t *greenyd, uint64_t *bluexn, uint64_t *bluexd, uint64_t *blueyn, uint64_t *blueyd, uint64_t *whitexn, uint64_t *whitexd, uint64_t *whiteyn, uint64_t *whiteyd);
bool ff_vive_side_mpeg_tc(uint64_t job, uint64_t value, uint64_t *name);
bool ff_vive_side_open(uint64_t job, uint64_t role, uint64_t data);
bool ff_vive_side_ratio_at(uint64_t base, uint64_t index, uint64_t *n, uint64_t *d);
bool ff_vive_side_rotation(uint64_t data, uint64_t *bits);
bool ff_vive_side_service(uint64_t data, uint64_t *service);
bool ff_vive_side_smpte_tc(uint64_t job, uint64_t value, uint64_t *name);
bool ff_vive_side_spherical(uint64_t data, uint64_t *name, uint64_t *cube, uint64_t *tile, uint64_t *yaw, uint64_t *pitch, uint64_t *roll);
bool ff_vive_side_spherical_padding(uint64_t data, uint64_t *padding);
bool ff_vive_side_stereo_geometry(uint64_t data, uint64_t *baseline, uint64_t *horizontal_disparity_adjustmentn, uint64_t *horizontal_disparity_adjustmentd, uint64_t *horizontal_field_of_viewn, uint64_t *horizontal_field_of_viewd);
bool ff_vive_side_stereo_signals(uint64_t data, uint64_t *kind, uint64_t *invert, uint64_t *view, uint64_t *eye);
bool ff_vive_side_text(uint64_t job, uint64_t *text);
bool ff_vive_side_truncated(uint64_t bits, uint64_t *value);
bool ff_vive_side_vivid_base(uint64_t data, uint64_t *base_param_m_pn, uint64_t *base_param_m_pd, uint64_t *base_param_m_mn, uint64_t *base_param_m_md, uint64_t *base_param_m_an, uint64_t *base_param_m_ad, uint64_t *base_param_m_bn, uint64_t *base_param_m_bd, uint64_t *base_param_m_nn, uint64_t *base_param_m_nd);
bool ff_vive_side_vivid_base_flag(uint64_t data, uint64_t *targeted_system_display_maximum_luminancen, uint64_t *targeted_system_display_maximum_luminanced, uint64_t *base_enable_flag);
bool ff_vive_side_vivid_delta(uint64_t data, uint64_t *base_param_k1, uint64_t *base_param_k2, uint64_t *base_param_k3, uint64_t *base_param_Delta_enable_mode, uint64_t *base_param_Deltan, uint64_t *base_param_Deltad);
bool ff_vive_side_vivid_gain(uint64_t data, uint64_t j, uint64_t *gainn, uint64_t *gaind);
bool ff_vive_side_vivid_head(uint64_t data, uint64_t *system_start_code, uint64_t *num_windows);
bool ff_vive_side_vivid_pixels(uint64_t data, uint64_t *minimum_maxrgbn, uint64_t *minimum_maxrgbd, uint64_t *average_maxrgbn, uint64_t *average_maxrgbd, uint64_t *variance_maxrgbn, uint64_t *variance_maxrgbd, uint64_t *maximum_maxrgbn, uint64_t *maximum_maxrgbd);
bool ff_vive_side_vivid_sat_count(uint64_t data, uint64_t *color_saturation_num);
bool ff_vive_side_vivid_sat_flag(uint64_t data, uint64_t *color_saturation_mapping_flag);
bool ff_vive_side_vivid_spline(uint64_t data, uint64_t k, uint64_t *spline);
bool ff_vive_side_vivid_spline_count(uint64_t data, uint64_t *splines);
bool ff_vive_side_vivid_spline_flag(uint64_t data, uint64_t *enabled);
bool ff_vive_side_vivid_spline_mb(uint64_t data, uint64_t *mbn, uint64_t *mbd);
bool ff_vive_side_vivid_spline_mode(uint64_t data, uint64_t *mode);
bool ff_vive_side_vivid_spline_terms(uint64_t data, uint64_t *th_enablen, uint64_t *th_enabled, uint64_t *th_delta1n, uint64_t *th_delta1d, uint64_t *th_delta2n, uint64_t *th_delta2d, uint64_t *enable_strengthn, uint64_t *enable_strengthd);
bool ff_vive_side_vivid_tone(uint64_t data, uint64_t j, uint64_t *tone);
bool ff_vive_side_vivid_tone_count(uint64_t data, uint64_t *tone_mapping_param_num);
bool ff_vive_side_vivid_tone_flag(uint64_t data, uint64_t *tone_mapping_mode_flag);
bool ff_vive_side_vivid_window(uint64_t data, uint64_t i, uint64_t *window);
#endif
