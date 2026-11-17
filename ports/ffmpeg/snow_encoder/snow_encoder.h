/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SNOW_ENCODER_H
#define VIVE_FFMPEG_SNOW_ENCODER_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

#include "coefficients_api.h"
#include "refinement_api.h"
#include "blocks_api.h"
#include "search_setup_api.h"
#include "search_api.h"
#include "lifecycle_api.h"

bool vse_write_bit(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsef_band(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsef_bits(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vsef_blocks(uint64_t, uint64_t);
bool vsef_coder(uint64_t, uint64_t);
bool vsef_edges(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsef_end_simd(uint64_t);
bool vsef_error(uint64_t, uint64_t, uint64_t);
bool vsef_estimate(uint64_t, uint64_t, uint64_t *);
bool vsef_facts(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vsef_finish_packet(uint64_t);
bool vsef_header(uint64_t);
bool vsef_input(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsef_keyflag(uint64_t);
bool vsef_lambda(uint64_t, uint64_t);
bool vsef_levels(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsef_logarithm(uint64_t, uint64_t *);
bool vsef_mark_bits(uint64_t, uint64_t, uint64_t);
bool vsef_models(uint64_t, uint64_t);
bool vsef_motion(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsef_motion_q(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vsef_packet(uint64_t, uint64_t, uint64_t *);
bool vsef_predict(uint64_t, uint64_t, uint64_t);
bool vsef_qlog(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsef_quality(uint64_t, uint64_t);
bool vsef_rate(uint64_t, uint64_t *);
bool vsef_resolution(uint64_t, uint64_t *);
bool vsef_rotate(uint64_t, uint64_t *);
bool vsef_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsef_scene(uint64_t, uint64_t *);
bool vsef_shape(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vsef_source(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vsef_stats(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsef_transform(uint64_t, uint64_t, uint64_t);
bool vsef_type(uint64_t, uint64_t);
bool vsef_weight(uint64_t, uint64_t);
bool vsef_whole_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vseh_band(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vseh_changes(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vseh_coding(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vseh_filter(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vseh_header(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vseh_put(uint64_t, uint64_t, uint64_t, uint64_t);
bool vseh_remember(uint64_t, uint64_t);
bool vseh_reset(uint64_t);
bool vseh_start(uint64_t, uint64_t);
bool vseh_tap(uint64_t, uint64_t, uint64_t, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_snow_encode_header(uint64_t);
bool vive_snow_encode_picture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *result);
bool vive_snow_forward_samples(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t, uint64_t, uint64_t);
bool vive_snow_load_row(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t, uint64_t);
bool vive_snow_remember_header(uint64_t, uint64_t);
bool vive_snow_restore_samples(uint8_t *p0, size_t n0, uint64_t, uint64_t);
bool vive_snow_square_error(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t, uint64_t *result);
bool vive_snow_write_code(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
#endif
