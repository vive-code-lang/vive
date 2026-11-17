/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_side_hdr10_head(uint64_t data, uint64_t *application_version, uint64_t *num_windows)
{
    const AVDynamicHDRPlus *p = (const AVDynamicHDRPlus *)(uintptr_t)data;
    *application_version = p->application_version;
    *num_windows = p->num_windows;
    return true;
}

bool ff_vive_side_hdr10_window(uint64_t data, uint64_t i, uint64_t *window)
{
    const AVDynamicHDRPlus *p = (const AVDynamicHDRPlus *)(uintptr_t)data;
    *window = (uintptr_t)&p->params[i];
    return true;
}

bool ff_vive_side_hdr10_corners(uint64_t data, uint64_t *window_upper_left_corner_xn, uint64_t *window_upper_left_corner_xd, uint64_t *window_upper_left_corner_yn, uint64_t *window_upper_left_corner_yd, uint64_t *window_lower_right_corner_xn, uint64_t *window_lower_right_corner_xd, uint64_t *window_lower_right_corner_yn, uint64_t *window_lower_right_corner_yd)
{
    const AVHDRPlusColorTransformParams *p = (const AVHDRPlusColorTransformParams *)(uintptr_t)data;
    *window_upper_left_corner_xn = (p->window_upper_left_corner_x).num; *window_upper_left_corner_xd = (p->window_upper_left_corner_x).den;
    *window_upper_left_corner_yn = (p->window_upper_left_corner_y).num; *window_upper_left_corner_yd = (p->window_upper_left_corner_y).den;
    *window_lower_right_corner_xn = (p->window_lower_right_corner_x).num; *window_lower_right_corner_xd = (p->window_lower_right_corner_x).den;
    *window_lower_right_corner_yn = (p->window_lower_right_corner_y).num; *window_lower_right_corner_yd = (p->window_lower_right_corner_y).den;
    return true;
}

bool ff_vive_side_hdr10_ellipse(uint64_t data, uint64_t *center_of_ellipse_x, uint64_t *center_of_ellipse_y, uint64_t *rotation_angle, uint64_t *semimajor_axis_internal_ellipse, uint64_t *semimajor_axis_external_ellipse, uint64_t *semiminor_axis_external_ellipse, uint64_t *overlap_process_option)
{
    const AVHDRPlusColorTransformParams *p = (const AVHDRPlusColorTransformParams *)(uintptr_t)data;
    *center_of_ellipse_x = p->center_of_ellipse_x;
    *center_of_ellipse_y = p->center_of_ellipse_y;
    *rotation_angle = p->rotation_angle;
    *semimajor_axis_internal_ellipse = p->semimajor_axis_internal_ellipse;
    *semimajor_axis_external_ellipse = p->semimajor_axis_external_ellipse;
    *semiminor_axis_external_ellipse = p->semiminor_axis_external_ellipse;
    *overlap_process_option = p->overlap_process_option;
    return true;
}

bool ff_vive_side_hdr10_target(uint64_t data, uint64_t *targeted_system_display_maximum_luminancen, uint64_t *targeted_system_display_maximum_luminanced)
{
    const AVDynamicHDRPlus *p = (const AVDynamicHDRPlus *)(uintptr_t)data;
    *targeted_system_display_maximum_luminancen = (p->targeted_system_display_maximum_luminance).num; *targeted_system_display_maximum_luminanced = (p->targeted_system_display_maximum_luminance).den;
    return true;
}

bool ff_vive_side_hdr10_target_flag(uint64_t data, uint64_t *has_target)
{
    const AVDynamicHDRPlus *p = (const AVDynamicHDRPlus *)(uintptr_t)data;
    *has_target = p->targeted_system_display_actual_peak_luminance_flag;
    return true;
}

bool ff_vive_side_hdr10_target_size(uint64_t data, uint64_t *rows, uint64_t *cols)
{
    const AVDynamicHDRPlus *p = (const AVDynamicHDRPlus *)(uintptr_t)data;
    *rows = p->num_rows_targeted_system_display_actual_peak_luminance;
    *cols = p->num_cols_targeted_system_display_actual_peak_luminance;
    return true;
}

bool ff_vive_side_hdr10_target_peak(uint64_t data, uint64_t r, uint64_t c, uint64_t *luminancen, uint64_t *luminanced)
{
    const AVDynamicHDRPlus *p = (const AVDynamicHDRPlus *)(uintptr_t)data;
    *luminancen = (p->targeted_system_display_actual_peak_luminance[r][c]).num; *luminanced = (p->targeted_system_display_actual_peak_luminance[r][c]).den;
    return true;
}

bool ff_vive_side_hdr10_master_flag(uint64_t data, uint64_t *has_master)
{
    const AVDynamicHDRPlus *p = (const AVDynamicHDRPlus *)(uintptr_t)data;
    *has_master = p->mastering_display_actual_peak_luminance_flag;
    return true;
}

bool ff_vive_side_hdr10_master_size(uint64_t data, uint64_t *rows, uint64_t *cols)
{
    const AVDynamicHDRPlus *p = (const AVDynamicHDRPlus *)(uintptr_t)data;
    *rows = p->num_rows_mastering_display_actual_peak_luminance;
    *cols = p->num_cols_mastering_display_actual_peak_luminance;
    return true;
}

bool ff_vive_side_hdr10_master_peak(uint64_t data, uint64_t r, uint64_t c, uint64_t *luminancen, uint64_t *luminanced)
{
    const AVDynamicHDRPlus *p = (const AVDynamicHDRPlus *)(uintptr_t)data;
    *luminancen = (p->mastering_display_actual_peak_luminance[r][c]).num; *luminanced = (p->mastering_display_actual_peak_luminance[r][c]).den;
    return true;
}

bool ff_vive_side_hdr10_maxscl(uint64_t data, uint64_t j, uint64_t *maximumn, uint64_t *maximumd)
{
    const AVHDRPlusColorTransformParams *p = (const AVHDRPlusColorTransformParams *)(uintptr_t)data;
    *maximumn = (p->maxscl[j]).num; *maximumd = (p->maxscl[j]).den;
    return true;
}

bool ff_vive_side_hdr10_distribution(uint64_t data, uint64_t *average_maxrgbn, uint64_t *average_maxrgbd, uint64_t *num_distribution_maxrgb_percentiles)
{
    const AVHDRPlusColorTransformParams *p = (const AVHDRPlusColorTransformParams *)(uintptr_t)data;
    *average_maxrgbn = (p->average_maxrgb).num; *average_maxrgbd = (p->average_maxrgb).den;
    *num_distribution_maxrgb_percentiles = p->num_distribution_maxrgb_percentiles;
    return true;
}

bool ff_vive_side_hdr10_percentile(uint64_t data, uint64_t j, uint64_t *percent, uint64_t *valuen, uint64_t *valued)
{
    const AVHDRPlusColorTransformParams *p = (const AVHDRPlusColorTransformParams *)(uintptr_t)data;
    *percent = p->distribution_maxrgb[j].percentage;
    *valuen = (p->distribution_maxrgb[j].percentile).num; *valued = (p->distribution_maxrgb[j].percentile).den;
    return true;
}

bool ff_vive_side_hdr10_bright(uint64_t data, uint64_t *fraction_bright_pixelsn, uint64_t *fraction_bright_pixelsd)
{
    const AVHDRPlusColorTransformParams *p = (const AVHDRPlusColorTransformParams *)(uintptr_t)data;
    *fraction_bright_pixelsn = (p->fraction_bright_pixels).num; *fraction_bright_pixelsd = (p->fraction_bright_pixels).den;
    return true;
}

bool ff_vive_side_hdr10_mapping(uint64_t data, uint64_t *tone_mapping_flag, uint64_t *color_saturation_mapping_flag)
{
    const AVHDRPlusColorTransformParams *p = (const AVHDRPlusColorTransformParams *)(uintptr_t)data;
    *tone_mapping_flag = p->tone_mapping_flag;
    *color_saturation_mapping_flag = p->color_saturation_mapping_flag;
    return true;
}

bool ff_vive_side_hdr10_knee(uint64_t data, uint64_t *knee_point_xn, uint64_t *knee_point_xd, uint64_t *knee_point_yn, uint64_t *knee_point_yd, uint64_t *num_bezier_curve_anchors)
{
    const AVHDRPlusColorTransformParams *p = (const AVHDRPlusColorTransformParams *)(uintptr_t)data;
    *knee_point_xn = (p->knee_point_x).num; *knee_point_xd = (p->knee_point_x).den;
    *knee_point_yn = (p->knee_point_y).num; *knee_point_yd = (p->knee_point_y).den;
    *num_bezier_curve_anchors = p->num_bezier_curve_anchors;
    return true;
}

bool ff_vive_side_hdr10_anchor(uint64_t data, uint64_t j, uint64_t *anchorn, uint64_t *anchord)
{
    const AVHDRPlusColorTransformParams *p = (const AVHDRPlusColorTransformParams *)(uintptr_t)data;
    *anchorn = (p->bezier_curve_anchors[j]).num; *anchord = (p->bezier_curve_anchors[j]).den;
    return true;
}

bool ff_vive_side_hdr10_weight(uint64_t data, uint64_t *color_saturation_weightn, uint64_t *color_saturation_weightd)
{
    const AVHDRPlusColorTransformParams *p = (const AVHDRPlusColorTransformParams *)(uintptr_t)data;
    *color_saturation_weightn = (p->color_saturation_weight).num; *color_saturation_weightd = (p->color_saturation_weight).den;
    return true;
}

bool ff_vive_side_vivid_head(uint64_t data, uint64_t *system_start_code, uint64_t *num_windows)
{
    const AVDynamicHDRVivid *p = (const AVDynamicHDRVivid *)(uintptr_t)data;
    *system_start_code = p->system_start_code;
    *num_windows = p->num_windows;
    return true;
}

bool ff_vive_side_vivid_window(uint64_t data, uint64_t i, uint64_t *window)
{
    const AVDynamicHDRVivid *p = (const AVDynamicHDRVivid *)(uintptr_t)data;
    *window = (uintptr_t)&p->params[i];
    return true;
}

bool ff_vive_side_vivid_pixels(uint64_t data, uint64_t *minimum_maxrgbn, uint64_t *minimum_maxrgbd, uint64_t *average_maxrgbn, uint64_t *average_maxrgbd, uint64_t *variance_maxrgbn, uint64_t *variance_maxrgbd, uint64_t *maximum_maxrgbn, uint64_t *maximum_maxrgbd)
{
    const AVHDRVividColorTransformParams *p = (const AVHDRVividColorTransformParams *)(uintptr_t)data;
    *minimum_maxrgbn = (p->minimum_maxrgb).num; *minimum_maxrgbd = (p->minimum_maxrgb).den;
    *average_maxrgbn = (p->average_maxrgb).num; *average_maxrgbd = (p->average_maxrgb).den;
    *variance_maxrgbn = (p->variance_maxrgb).num; *variance_maxrgbd = (p->variance_maxrgb).den;
    *maximum_maxrgbn = (p->maximum_maxrgb).num; *maximum_maxrgbd = (p->maximum_maxrgb).den;
    return true;
}

bool ff_vive_side_vivid_tone_flag(uint64_t data, uint64_t *tone_mapping_mode_flag)
{
    const AVHDRVividColorTransformParams *p = (const AVHDRVividColorTransformParams *)(uintptr_t)data;
    *tone_mapping_mode_flag = p->tone_mapping_mode_flag;
    return true;
}

bool ff_vive_side_vivid_tone_count(uint64_t data, uint64_t *tone_mapping_param_num)
{
    const AVHDRVividColorTransformParams *p = (const AVHDRVividColorTransformParams *)(uintptr_t)data;
    *tone_mapping_param_num = p->tone_mapping_param_num;
    return true;
}

bool ff_vive_side_vivid_tone(uint64_t data, uint64_t j, uint64_t *tone)
{
    const AVHDRVividColorTransformParams *p = (const AVHDRVividColorTransformParams *)(uintptr_t)data;
    *tone = (uintptr_t)&p->tm_params[j];
    return true;
}

bool ff_vive_side_vivid_base_flag(uint64_t data, uint64_t *targeted_system_display_maximum_luminancen, uint64_t *targeted_system_display_maximum_luminanced, uint64_t *base_enable_flag)
{
    const AVHDRVividColorToneMappingParams *p = (const AVHDRVividColorToneMappingParams *)(uintptr_t)data;
    *targeted_system_display_maximum_luminancen = (p->targeted_system_display_maximum_luminance).num; *targeted_system_display_maximum_luminanced = (p->targeted_system_display_maximum_luminance).den;
    *base_enable_flag = p->base_enable_flag;
    return true;
}

bool ff_vive_side_vivid_base(uint64_t data, uint64_t *base_param_m_pn, uint64_t *base_param_m_pd, uint64_t *base_param_m_mn, uint64_t *base_param_m_md, uint64_t *base_param_m_an, uint64_t *base_param_m_ad, uint64_t *base_param_m_bn, uint64_t *base_param_m_bd, uint64_t *base_param_m_nn, uint64_t *base_param_m_nd)
{
    const AVHDRVividColorToneMappingParams *p = (const AVHDRVividColorToneMappingParams *)(uintptr_t)data;
    *base_param_m_pn = (p->base_param_m_p).num; *base_param_m_pd = (p->base_param_m_p).den;
    *base_param_m_mn = (p->base_param_m_m).num; *base_param_m_md = (p->base_param_m_m).den;
    *base_param_m_an = (p->base_param_m_a).num; *base_param_m_ad = (p->base_param_m_a).den;
    *base_param_m_bn = (p->base_param_m_b).num; *base_param_m_bd = (p->base_param_m_b).den;
    *base_param_m_nn = (p->base_param_m_n).num; *base_param_m_nd = (p->base_param_m_n).den;
    return true;
}

bool ff_vive_side_vivid_delta(uint64_t data, uint64_t *base_param_k1, uint64_t *base_param_k2, uint64_t *base_param_k3, uint64_t *base_param_Delta_enable_mode, uint64_t *base_param_Deltan, uint64_t *base_param_Deltad)
{
    const AVHDRVividColorToneMappingParams *p = (const AVHDRVividColorToneMappingParams *)(uintptr_t)data;
    *base_param_k1 = p->base_param_k1;
    *base_param_k2 = p->base_param_k2;
    *base_param_k3 = p->base_param_k3;
    *base_param_Delta_enable_mode = p->base_param_Delta_enable_mode;
    *base_param_Deltan = (p->base_param_Delta).num; *base_param_Deltad = (p->base_param_Delta).den;
    return true;
}

bool ff_vive_side_vivid_spline_flag(uint64_t data, uint64_t *enabled)
{
    const AVHDRVividColorToneMappingParams *p = (const AVHDRVividColorToneMappingParams *)(uintptr_t)data;
    *enabled = p->three_Spline_enable_flag;
    return true;
}

bool ff_vive_side_vivid_spline_count(uint64_t data, uint64_t *splines)
{
    const AVHDRVividColorToneMappingParams *p = (const AVHDRVividColorToneMappingParams *)(uintptr_t)data;
    *splines = p->three_Spline_num;
    return true;
}

bool ff_vive_side_vivid_spline(uint64_t data, uint64_t k, uint64_t *spline)
{
    const AVHDRVividColorToneMappingParams *p = (const AVHDRVividColorToneMappingParams *)(uintptr_t)data;
    *spline = (uintptr_t)&p->three_spline[k];
    return true;
}

bool ff_vive_side_vivid_spline_mode(uint64_t data, uint64_t *mode)
{
    const AVHDRVivid3SplineParams *p = (const AVHDRVivid3SplineParams *)(uintptr_t)data;
    *mode = p->th_mode;
    return true;
}

bool ff_vive_side_vivid_spline_mb(uint64_t data, uint64_t *mbn, uint64_t *mbd)
{
    const AVHDRVivid3SplineParams *p = (const AVHDRVivid3SplineParams *)(uintptr_t)data;
    *mbn = (p->th_enable_mb).num; *mbd = (p->th_enable_mb).den;
    return true;
}

bool ff_vive_side_vivid_spline_terms(uint64_t data, uint64_t *th_enablen, uint64_t *th_enabled, uint64_t *th_delta1n, uint64_t *th_delta1d, uint64_t *th_delta2n, uint64_t *th_delta2d, uint64_t *enable_strengthn, uint64_t *enable_strengthd)
{
    const AVHDRVivid3SplineParams *p = (const AVHDRVivid3SplineParams *)(uintptr_t)data;
    *th_enablen = (p->th_enable).num; *th_enabled = (p->th_enable).den;
    *th_delta1n = (p->th_delta1).num; *th_delta1d = (p->th_delta1).den;
    *th_delta2n = (p->th_delta2).num; *th_delta2d = (p->th_delta2).den;
    *enable_strengthn = (p->enable_strength).num; *enable_strengthd = (p->enable_strength).den;
    return true;
}

bool ff_vive_side_vivid_sat_flag(uint64_t data, uint64_t *color_saturation_mapping_flag)
{
    const AVHDRVividColorTransformParams *p = (const AVHDRVividColorTransformParams *)(uintptr_t)data;
    *color_saturation_mapping_flag = p->color_saturation_mapping_flag;
    return true;
}

bool ff_vive_side_vivid_sat_count(uint64_t data, uint64_t *color_saturation_num)
{
    const AVHDRVividColorTransformParams *p = (const AVHDRVividColorTransformParams *)(uintptr_t)data;
    *color_saturation_num = p->color_saturation_num;
    return true;
}

bool ff_vive_side_vivid_gain(uint64_t data, uint64_t j, uint64_t *gainn, uint64_t *gaind)
{
    const AVHDRVividColorTransformParams *p = (const AVHDRVividColorTransformParams *)(uintptr_t)data;
    *gainn = (p->color_saturation_gain[j]).num; *gaind = (p->color_saturation_gain[j]).den;
    return true;
}
