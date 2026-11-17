/* SPDX-License-Identifier: LGPL-2.1-or-later */

#if CBS_AV1_OBU_TILE_LIST
AV1_FIELD0(1000, AV1RawTileList, output_frame_width_in_tiles_minus_1, "output_frame_width_in_tiles_minus_1")
AV1_FIELD0(1001, AV1RawTileList, output_frame_height_in_tiles_minus_1, "output_frame_height_in_tiles_minus_1")
AV1_FIELD0(1002, AV1RawTileList, tile_count_minus_1, "tile_count_minus_1")

#endif

#if CBS_AV1_OBU_METADATA
AV1_FIELD0(1010, AV1RawMetadata, metadata_type, "metadata_type")

AV1_FIELD0(1020, AV1RawMetadataHDRCLL, max_cll, "max_cll")
AV1_FIELD0(1021, AV1RawMetadataHDRCLL, max_fall, "max_fall")

AV1_FIELD1(1030, AV1RawMetadataHDRMDCV, primary_chromaticity_x, "primary_chromaticity_x[i]")
AV1_FIELD1(1031, AV1RawMetadataHDRMDCV, primary_chromaticity_y, "primary_chromaticity_y[i]")
AV1_FIELD0(1032, AV1RawMetadataHDRMDCV, white_point_chromaticity_x, "white_point_chromaticity_x")
AV1_FIELD0(1033, AV1RawMetadataHDRMDCV, white_point_chromaticity_y, "white_point_chromaticity_y")
AV1_FIELD0(1034, AV1RawMetadataHDRMDCV, luminance_max, "luminance_max")
AV1_FIELD0(1035, AV1RawMetadataHDRMDCV, luminance_min, "luminance_min")

AV1_FIELD0(1040, AV1RawMetadataScalability, scalability_mode_idc, "scalability_mode_idc")
AV1_FIELD0(1041, AV1RawMetadataScalability, spatial_layers_cnt_minus_1, "spatial_layers_cnt_minus_1")
AV1_FIELD0(1042, AV1RawMetadataScalability, spatial_layer_dimensions_present_flag, "spatial_layer_dimensions_present_flag")
AV1_FIELD0(1043, AV1RawMetadataScalability, spatial_layer_description_present_flag, "spatial_layer_description_present_flag")
AV1_FIELD0(1044, AV1RawMetadataScalability, temporal_group_description_present_flag, "temporal_group_description_present_flag")
AV1_FIELD0(1045, AV1RawMetadataScalability, scalability_structure_reserved_3bits, "scalability_structure_reserved_3bits")
AV1_FIELD1(1046, AV1RawMetadataScalability, spatial_layer_max_width, "spatial_layer_max_width[i]")
AV1_FIELD1(1047, AV1RawMetadataScalability, spatial_layer_max_height, "spatial_layer_max_height[i]")
AV1_FIELD1(1048, AV1RawMetadataScalability, spatial_layer_ref_id, "spatial_layer_ref_id[i]")
AV1_FIELD0(1049, AV1RawMetadataScalability, temporal_group_size, "temporal_group_size")
AV1_FIELD1(1050, AV1RawMetadataScalability, temporal_group_temporal_id, "temporal_group_temporal_id[i]")
AV1_FIELD1(1051, AV1RawMetadataScalability, temporal_group_temporal_switching_up_point_flag, "temporal_group_temporal_switching_up_point_flag[i]")
AV1_FIELD1(1052, AV1RawMetadataScalability, temporal_group_spatial_switching_up_point_flag, "temporal_group_spatial_switching_up_point_flag[i]")
AV1_FIELD1(1053, AV1RawMetadataScalability, temporal_group_ref_cnt, "temporal_group_ref_cnt[i]")
AV1_FIELD2(1054, AV1RawMetadataScalability, temporal_group_ref_pic_diff, "temporal_group_ref_pic_diff[i][j]")

AV1_FIELD0(1060, AV1RawMetadataITUTT35, itu_t_t35_country_code, "itu_t_t35_country_code")
AV1_FIELD0(1061, AV1RawMetadataITUTT35, itu_t_t35_country_code_extension_byte, "itu_t_t35_country_code_extension_byte")
AV1_POINTER(1062, AV1RawMetadataITUTT35, payload, "itu_t_t35_payload_bytes[i]")

AV1_FIELD0(1070, AV1RawMetadataTimecode, counting_type, "counting_type")
AV1_FIELD0(1071, AV1RawMetadataTimecode, full_timestamp_flag, "full_timestamp_flag")
AV1_FIELD0(1072, AV1RawMetadataTimecode, discontinuity_flag, "discontinuity_flag")
AV1_FIELD0(1073, AV1RawMetadataTimecode, cnt_dropped_flag, "cnt_dropped_flag")
AV1_FIELD0(1074, AV1RawMetadataTimecode, n_frames, "n_frames")
AV1_FIELD0(1075, AV1RawMetadataTimecode, seconds_value, "seconds_value")
AV1_FIELD0(1076, AV1RawMetadataTimecode, minutes_value, "minutes_value")
AV1_FIELD0(1077, AV1RawMetadataTimecode, hours_value, "hours_value")
AV1_FIELD0(1078, AV1RawMetadataTimecode, seconds_flag, "seconds_flag")
AV1_FIELD0(1079, AV1RawMetadataTimecode, minutes_flag, "minutes_flag")
AV1_FIELD0(1080, AV1RawMetadataTimecode, hours_flag, "hours_flag")
AV1_FIELD0(1081, AV1RawMetadataTimecode, time_offset_length, "time_offset_length")
AV1_FIELD0(1082, AV1RawMetadataTimecode, time_offset_value, "time_offset_value")

AV1_POINTER(1090, AV1RawMetadataUnknown, payload, "payload[i]")

#endif

#if CBS_AV1_OBU_PADDING
AV1_POINTER(1091, AV1RawPadding, payload, "obu_padding_byte[i]")
#endif
