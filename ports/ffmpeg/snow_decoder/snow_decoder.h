/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SNOW_DECODER_H
#define VIVE_FFMPEG_SNOW_DECODER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vsdb_code(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsdb_input(uint64_t, uint64_t *);
bool vsdb_invalid_reference(uint64_t);
bool vsdb_node(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsdb_store(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdc_code(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsdc_corr(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdc_damage(uint64_t);
bool vsdc_expand(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsdc_quant(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdc_row(uint64_t, uint64_t, uint64_t *);
bool vsdf_attach(uint64_t, uint64_t, uint64_t *);
bool vsdf_band_height(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsdf_begin_inverse(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdf_blocks(uint64_t, uint64_t *);
bool vsdf_buffer(uint64_t, uint64_t, uint64_t *);
bool vsdf_close(uint64_t);
bool vsdf_common(uint64_t, uint64_t *);
bool vsdf_debug_copy(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdf_debug_predict(uint64_t, uint64_t);
bool vsdf_debug_zero(uint64_t, uint64_t, uint64_t);
bool vsdf_dimensions(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vsdf_drop_preview(uint64_t);
bool vsdf_fast(uint64_t, uint64_t, uint64_t);
bool vsdf_finish_math(uint64_t);
bool vsdf_flush(uint64_t);
bool vsdf_formats(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vsdf_header(uint64_t, uint64_t *);
bool vsdf_inverse(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdf_log(uint64_t, uint64_t);
bool vsdf_make_blocks(uint64_t, uint64_t *, uint64_t *);
bool vsdf_motion_alloc(uint64_t, uint64_t, uint64_t *);
bool vsdf_motion_free(uint64_t);
bool vsdf_motion_reset(uint64_t);
bool vsdf_motion_size(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsdf_packet(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vsdf_plane(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsdf_pool_drop(uint64_t);
bool vsdf_pool_new(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsdf_predict(uint64_t, uint64_t, uint64_t);
bool vsdf_project(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdf_ready(uint64_t, uint64_t *);
bool vsdf_release(uint64_t, uint64_t);
bool vsdf_release_ref(uint64_t, uint64_t);
bool vsdf_rescale(uint64_t, uint64_t, uint64_t);
bool vsdf_rotate(uint64_t, uint64_t *);
bool vsdf_size(uint64_t, uint64_t, uint64_t);
bool vsdf_taps(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vsdf_transfer(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsdf_type(uint64_t, uint64_t);
bool vsdf_unpack(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdh_band_q(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsdh_code(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsdh_coeff(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdh_color(uint64_t, uint64_t);
bool vsdh_copy(uint64_t);
bool vsdh_diagonal(uint64_t, uint64_t, uint64_t);
bool vsdh_first(uint64_t, uint64_t, uint64_t *);
bool vsdh_inter(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdh_key(uint64_t, uint64_t);
bool vsdh_levels(uint64_t, uint64_t);
bool vsdh_log(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdh_refs(uint64_t, uint64_t);
bool vsdh_reset(uint64_t);
bool vsdh_sampling(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdh_scalable(uint64_t, uint64_t);
bool vsdh_set_q(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdh_stream(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdh_taps(uint64_t, uint64_t, uint64_t);
bool vsdh_traits(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vsdp_blend(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdp_export(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdp_key_row(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdp_predict(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_snow_copy_samples(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_correlate_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_decode_blocks(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_snow_decode_frame(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_snow_decode_header(uint64_t, uint64_t, uint64_t *);
bool vive_snow_decoder_close(uint64_t);
bool vive_snow_dequantize_row(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_expand_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_snow_key_line(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_predict_slice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_project_band(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_snow_read_code(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_snow_scale_residual(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_snow_start_coder(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_snow_unpack_coefficients(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
#endif
