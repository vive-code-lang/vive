/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H26X_METADATA_H
#define VIVE_H26X_METADATA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_h264_metadata_fragment(uint64_t job, uint64_t count, uint64_t packet, uint64_t aud);
bool vive_h264_metadata_uuid(const uint8_t *text, size_t len, uint8_t *uuid, size_t size,
                             uint64_t *payload);
bool vive_h265_metadata_fragment(uint64_t job, uint64_t count, uint64_t packet, uint64_t aud,
                                 uint64_t level, uint64_t guess);
bool vive_h266_metadata_delimiter(uint64_t job, uint64_t count, uint64_t packet, uint64_t aud);

bool ff_meta_h264_aspect(uint64_t, uint64_t);
bool ff_meta_h264_atan2(uint64_t, uint64_t, uint64_t *);
bool ff_meta_h264_attach_matrix(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_meta_h264_avc_options(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h264_bad_aud(uint64_t);
bool ff_meta_h264_bad_crop(uint64_t, uint64_t, uint64_t);
bool ff_meta_h264_chroma_option(uint64_t, uint64_t *);
bool ff_meta_h264_clear_constraints(uint64_t);
bool ff_meta_h264_colour_options(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h264_colour_values(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h264_constraint(uint64_t);
bool ff_meta_h264_content(uint64_t, uint64_t, uint64_t *);
bool ff_meta_h264_count(uint64_t, uint64_t *);
bool ff_meta_h264_crop_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h264_crop_options(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h264_delete(uint64_t, uint64_t);
bool ff_meta_h264_delete_sei(uint64_t, uint64_t);
bool ff_meta_h264_enable_vui(uint64_t);
bool ff_meta_h264_finish(uint64_t);
bool ff_meta_h264_fixed(uint64_t, uint64_t);
bool ff_meta_h264_fragment_options(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h264_guess(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_meta_h264_hrd(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h264_hypot(uint64_t, uint64_t, uint64_t *);
bool ff_meta_h264_insert(uint64_t, uint64_t);
bool ff_meta_h264_insert_orientation(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_meta_h264_layout(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h264_level(uint64_t, uint64_t);
bool ff_meta_h264_matrix(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h264_matrix_warning(uint64_t);
bool ff_meta_h264_next_orientation(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h264_orientation_options(uint64_t, uint64_t *, uint64_t *);
bool ff_meta_h264_overscan(uint64_t, uint64_t);
bool ff_meta_h264_payload(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h264_profile(uint64_t, uint64_t *);
bool ff_meta_h264_put_chroma(uint64_t, uint64_t);
bool ff_meta_h264_put_colour(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_meta_h264_put_crop(uint64_t, uint64_t, uint64_t);
bool ff_meta_h264_put_time(uint64_t, uint64_t, uint64_t);
bool ff_meta_h264_ratios(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h264_remove_orientation(uint64_t);
bool ff_meta_h264_rint(uint64_t, uint64_t *);
bool ff_meta_h264_sar(uint64_t, uint64_t, uint64_t);
bool ff_meta_h264_slice(uint64_t, uint64_t, uint64_t *);
bool ff_meta_h264_time(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h264_type(uint64_t, uint64_t, uint64_t *);
bool ff_meta_h264_user(uint64_t);

bool ff_meta_h265_aspect(uint64_t, uint64_t);
bool ff_meta_h265_bad_crop(uint64_t, uint64_t, uint64_t);
bool ff_meta_h265_bad_dimension(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_meta_h265_chroma_option(uint64_t, uint64_t *);
bool ff_meta_h265_clear_ticks(uint64_t);
bool ff_meta_h265_colour_options(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h265_colour_values(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h265_content(uint64_t, uint64_t, uint64_t *);
bool ff_meta_h265_count(uint64_t, uint64_t *);
bool ff_meta_h265_crop_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h265_crop_options(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h265_delete(uint64_t, uint64_t);
bool ff_meta_h265_dimensions(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h265_enable_vui(uint64_t);
bool ff_meta_h265_guess(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_meta_h265_hrd(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h265_insert(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_meta_h265_nal(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h265_pps_info(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h265_put_chroma(uint64_t, uint64_t);
bool ff_meta_h265_put_colour(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_meta_h265_put_crop(uint64_t, uint64_t, uint64_t);
bool ff_meta_h265_put_ticks(uint64_t, uint64_t);
bool ff_meta_h265_put_time(uint64_t, uint64_t, uint64_t);
bool ff_meta_h265_ratios(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h265_sar(uint64_t, uint64_t, uint64_t);
bool ff_meta_h265_slice(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_meta_h265_sps_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h265_sps_level(uint64_t, uint64_t);
bool ff_meta_h265_ticks(uint64_t, uint64_t *);
bool ff_meta_h265_type(uint64_t, uint64_t, uint64_t *);
bool ff_meta_h265_vps_clear(uint64_t);
bool ff_meta_h265_vps_info(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h265_vps_level(uint64_t, uint64_t);
bool ff_meta_h265_vps_poc(uint64_t, uint64_t);
bool ff_meta_h265_vps_time(uint64_t, uint64_t, uint64_t);
bool ff_meta_h265_warn(uint64_t);

bool ff_meta_h266_delete(uint64_t, uint64_t);
bool ff_meta_h266_embedded(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_meta_h266_insert(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_meta_h266_missing(uint64_t);
bool ff_meta_h266_nal(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_meta_h266_picture(uint64_t, uint64_t, uint64_t *);
bool ff_meta_h266_slice(uint64_t, uint64_t, uint64_t *);
bool ff_meta_h266_type(uint64_t, uint64_t, uint64_t *);
#endif
