/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP56_RESIZE_H
#define VIVE_VP56_RESIZE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vp56_vector_predictors(const uint8_t *grid, size_t grid_size,
                                 const uint8_t *offsets, size_t offsets_size,
                                 const uint8_t *owners, size_t owners_size,
                                 uint64_t width, uint64_t height, uint64_t row, uint64_t column,
                                 uint64_t reference, uint64_t stride, uint64_t type_at,
                                 uint64_t vector_at, uint64_t owner_stride, uint64_t prior_rank,
                                 uint8_t *candidates, size_t candidates_size,
                                 uint64_t *first_rank, uint64_t *context);
bool vive_vp56_mb_type_probabilities(const uint8_t *stats, size_t stats_size,
                                     uint8_t *probabilities, size_t probabilities_size);
bool vive_vp56_prepare_models(uint64_t context, uint64_t key, uint8_t *macroblocks, size_t bytes,
                              uint64_t stride, uint64_t type_offset, uint64_t intra, uint64_t *status);
bool vive_vp56_prepare_picture(uint64_t context, const uint8_t *packet, size_t size,
                               uint64_t packed, uint64_t decode_alpha, uint64_t primary_filter,
                               uint64_t alpha_filter, uint64_t invalid, uint64_t *status);
bool vive_vp56_macroblock_extent(uint64_t pixels, uint64_t *blocks);
bool vive_vp56_resize(uint64_t context, uint64_t invalid, uint64_t nomem, uint64_t *status);
bool vive_vp56_frames_acquire(uint64_t context, uint64_t count, uint64_t nomem, uint64_t *status);
bool vive_vp56_frames_release(uint64_t context, uint64_t count);
bool vive_vp56_reference_ready(uint64_t key, uint64_t previous, uint64_t invalid, uint64_t *status);
bool vive_vp56_stage_reference(uint64_t context, uint64_t key, uint64_t golden, uint64_t *status);
bool vive_vp56_publish_pictures(uint64_t primary, uint64_t alpha, uint64_t dispatch,
                                uint64_t color_result, uint64_t alpha_result,
                                uint64_t discarded, uint64_t invalid, uint64_t *status);
#endif

bool ff_vp56_resize_shape(uint64_t context, uint64_t *width, uint64_t *height, uint64_t *flip,
                          uint64_t *line0, uint64_t *line1, uint64_t *line2, uint64_t *line3);
bool ff_vp56_resize_store(uint64_t context, uint64_t width, uint64_t height,
                          uint64_t half_width, uint64_t half_height, uint64_t mb_width,
                          uint64_t mb_height, uint64_t line0, uint64_t line1,
                          uint64_t line2, uint64_t line3);
bool ff_vp56_resize_reject(uint64_t context);
bool ff_vp56_resize_above(uint64_t context, uint64_t count);
bool ff_vp56_resize_macroblocks(uint64_t context, uint64_t count);
bool ff_vp56_resize_edge(uint64_t context, uint64_t bytes);
bool ff_vp56_resize_slots(uint64_t context, uint64_t *above, uint64_t *macroblocks,
                          uint64_t *edge, uint64_t *alpha);
bool ff_vp56_resize_offset(uint64_t context, uint64_t distance);
bool ff_vp56_intake_primary(uint64_t context, uint64_t offset, uint64_t size, uint64_t *status);
bool ff_vp56_intake_acquire(uint64_t context, uint64_t header, uint64_t *status);
bool ff_vp56_intake_alpha(uint64_t context, uint64_t offset, uint64_t size, uint64_t *status);
bool ff_vp56_intake_reject(uint64_t context, uint64_t status);
bool ff_vp56_models_key(uint64_t context);
bool ff_vp56_models_inter(uint64_t context);
bool ff_vp56_models_coefficients(uint64_t context, uint64_t *status);
bool ff_vp56_descriptor_slot(uint64_t context, uint64_t index, uint64_t *slot);
bool ff_vp56_descriptor_new(uint64_t *descriptor);
bool ff_vp56_descriptor_store(uint64_t slot, uint64_t descriptor);
bool ff_vp56_descriptor_free(uint64_t slot);
bool ff_vp56_picture_stage(uint64_t context, uint64_t *status);
bool ff_vp56_picture_pending(uint64_t context, uint64_t *pending);
bool ff_vp56_picture_unref(uint64_t context, uint64_t slot);
bool ff_vp56_picture_swap(uint64_t context, uint64_t first, uint64_t second);
#endif
