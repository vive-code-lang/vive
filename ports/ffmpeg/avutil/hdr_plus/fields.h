/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The public FFmpeg record supplies the C types and field layout. */
#define HDRPLUS_FIELDS(X) \
    X(app_version, HEADER, INTEGER, application_version) \
    X(windows, HEADER, INTEGER, num_windows) \
    X(left, WINDOW, RATIONAL, window_upper_left_corner_x) \
    X(top, WINDOW, RATIONAL, window_upper_left_corner_y) \
    X(right, WINDOW, RATIONAL, window_lower_right_corner_x) \
    X(bottom, WINDOW, RATIONAL, window_lower_right_corner_y) \
    X(center_x, WINDOW, INTEGER, center_of_ellipse_x) \
    X(center_y, WINDOW, INTEGER, center_of_ellipse_y) \
    X(angle, WINDOW, INTEGER, rotation_angle) \
    X(inner_axis, WINDOW, INTEGER, semimajor_axis_internal_ellipse) \
    X(outer_axis, WINDOW, INTEGER, semimajor_axis_external_ellipse) \
    X(minor_axis, WINDOW, INTEGER, semiminor_axis_external_ellipse) \
    X(overlap, WINDOW, INTEGER, overlap_process_option) \
    X(target_lum, HEADER, RATIONAL, targeted_system_display_maximum_luminance) \
    X(target_peak, HEADER, INTEGER, targeted_system_display_actual_peak_luminance_flag) \
    X(target_rows, HEADER, INTEGER, num_rows_targeted_system_display_actual_peak_luminance) \
    X(target_cols, HEADER, INTEGER, num_cols_targeted_system_display_actual_peak_luminance) \
    X(target_sample, HEADER, RATIONAL, targeted_system_display_actual_peak_luminance[i][j]) \
    X(maxscl, WINDOW, RATIONAL, maxscl[i]) \
    X(avg, WINDOW, RATIONAL, average_maxrgb) \
    X(percentiles, WINDOW, INTEGER, num_distribution_maxrgb_percentiles) \
    X(percentage, WINDOW, INTEGER, distribution_maxrgb[i].percentage) \
    X(percentile, WINDOW, RATIONAL, distribution_maxrgb[i].percentile) \
    X(bright, WINDOW, RATIONAL, fraction_bright_pixels) \
    X(master_peak, HEADER, INTEGER, mastering_display_actual_peak_luminance_flag) \
    X(master_rows, HEADER, INTEGER, num_rows_mastering_display_actual_peak_luminance) \
    X(master_cols, HEADER, INTEGER, num_cols_mastering_display_actual_peak_luminance) \
    X(master_sample, HEADER, RATIONAL, mastering_display_actual_peak_luminance[i][j]) \
    X(tone, WINDOW, INTEGER, tone_mapping_flag) \
    X(knee_x, WINDOW, RATIONAL, knee_point_x) \
    X(knee_y, WINDOW, RATIONAL, knee_point_y) \
    X(anchors, WINDOW, INTEGER, num_bezier_curve_anchors) \
    X(anchor, WINDOW, RATIONAL, bezier_curve_anchors[i]) \
    X(saturation, WINDOW, INTEGER, color_saturation_mapping_flag) \
    X(weight, WINDOW, RATIONAL, color_saturation_weight)
