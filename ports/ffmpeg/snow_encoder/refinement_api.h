/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SNOW_ENCODER_REFINEMENT_API_H
#define VIVE_SNOW_ENCODER_REFINEMENT_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vsrf_blend(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsrf_cache_entry(uint64_t, uint64_t, uint64_t *);
bool vsrf_cache_write(uint64_t, uint64_t, uint64_t);
bool vsrf_clear_cache(uint64_t);
bool vsrf_clear_pred(uint64_t, uint64_t, uint64_t);
bool vsrf_compare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsrf_copy_input(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsrf_copy_scratch(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsrf_dc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsrf_dc_line(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsrf_edges(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsrf_generation(uint64_t, uint64_t *);
bool vsrf_log(uint64_t, uint64_t, uint64_t);
bool vsrf_motion_estimate(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsrf_node(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsrf_overlap(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsrf_plane(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vsrf_predict(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsrf_predict_mv(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsrf_reference_score(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsrf_restore_coder(uint64_t);
bool vsrf_score(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsrf_seed(uint64_t, uint64_t, uint64_t);
bool vsrf_set_generation(uint64_t, uint64_t);
bool vsrf_store_estimate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsrf_store_node(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsrf_tile(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsrf_trial(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_snow_refine_blend_line(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_snow_refine_dc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_snow_refine_dc_line(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_snow_refine_edges(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_refine_motion(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_refine_score(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_snow_refine_tile(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_snow_refine_trial(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
#endif
