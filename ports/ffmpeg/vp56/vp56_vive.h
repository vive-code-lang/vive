/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP56, Copyright (C) 2006 Aurelien Jacobs <aurel@gnuage.org>. */
#ifndef VIVE_VP56_H
#define VIVE_VP56_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vp56_save_header(uint64_t handle, uint64_t context, uint64_t slot);
bool ff_vp56_restore_header(uint64_t handle, uint64_t context, uint64_t slot);
bool ff_vp56_parse_plane(uint64_t handle, uint64_t context, uint64_t offset, uint64_t size,
                         uint64_t *status);
bool ff_vp56_reference_state(uint64_t context, uint64_t *key, uint64_t *previous);
bool ff_vp56_mark_key(uint64_t context);
bool ff_vp56_get_buffer(uint64_t context, uint64_t *status);
bool ff_vp56_reset_dimensions(uint64_t context);
bool ff_vp56_attach_alpha(uint64_t color, uint64_t alpha, uint64_t *status);
bool ff_vp56_free_blocks(uint64_t context);
bool ff_vp56_save_dimensions(uint64_t handle);
bool ff_vp56_restore_dimensions(uint64_t handle);
bool ff_vp56_alpha_size_changed(uint64_t context);
bool ff_vp56_huffman(uint64_t context, uint64_t *enabled);
bool ff_vp56_save_model(uint64_t handle, uint64_t context, uint64_t slot);
bool ff_vp56_restore_model(uint64_t handle, uint64_t context, uint64_t slot);
bool ff_vp56_execute(uint64_t handle, uint64_t jobs, uint64_t *dispatch, uint64_t *color,
                     uint64_t *alpha, uint64_t *discarded);
bool ff_vp56_publish_frame(uint64_t handle, uint64_t *status);
bool ff_vp56_model_kind(uint64_t context, uint64_t key);
bool ff_vp56_model_defaults(uint64_t context);
bool ff_vp56_model_types(uint64_t context);
bool ff_vp56_model_vectors(uint64_t context);
bool ff_vp56_model_previous(uint64_t context);
bool ff_vp56_models_coefficients(uint64_t context, uint64_t *status);
bool ff_vp56_mark_interlaced(uint64_t ctx, uint64_t probability);
bool ff_vp56_set_field(uint64_t ctx, uint64_t field);
bool ff_vp56_reset_dc(uint64_t ctx, uint64_t chroma);
bool ff_vp56_clear_reference(uint64_t ctx, uint64_t above, uint64_t index, uint64_t ref);
bool ff_vp56_reset_row(uint64_t ctx, uint64_t last);
bool ff_vp56_position(uint64_t ctx, uint64_t b, uint64_t above, uint64_t offset);
bool ff_vp56_advance_block(uint64_t ctx, uint64_t b, uint64_t step, uint64_t pixels);
bool ff_vp56_decode_vectors(uint64_t ctx, uint64_t row, uint64_t col, uint64_t *kind);
bool ff_vp56_conceal_vectors(uint64_t ctx, uint64_t row, uint64_t col, uint64_t *kind);
bool ff_vp56_read_coefficients(uint64_t ctx, uint64_t *status);
bool ff_vp56_set_clean(uint64_t ctx);
bool ff_vp56_discard(uint64_t ctx);
bool ff_vp56_render_start(uint64_t ctx, uint64_t ref, uint64_t *valid, uint64_t *field,
                          uint64_t *pitch, uint64_t *edge, uint64_t *deblock,
                          uint64_t *vp5, uint64_t *filtered, uint64_t *quant,
                          uint64_t *skip, uint64_t *key);
bool ff_vp56_predict_dc(uint64_t ctx, uint64_t ref);
bool ff_vp56_block_layout(uint64_t ctx, uint64_t b, uint64_t plane, uint64_t ref,
                          uint64_t *src, uint64_t *dst, uint64_t *width, uint64_t *height,
                          uint64_t *stride, uint64_t *pos, uint64_t *selector);
bool ff_vp56_block_vector(uint64_t ctx, uint64_t b, uint64_t *mx, uint64_t *my, uint64_t *divisor);
bool ff_vp56_extend_edge(uint64_t ctx, uint64_t src, uint64_t pos, uint64_t stride, uint64_t x,
                         uint64_t y, uint64_t width, uint64_t height, uint64_t rows);
bool ff_vp56_copy_pixels(uint64_t ctx, uint64_t dst, uint64_t offset, uint64_t src,
                         uint64_t pos, uint64_t stride, uint64_t wide, uint64_t rows);
bool ff_vp56_filter_edge(uint64_t ctx, uint64_t src, uint64_t pos, uint64_t stride,
                         uint64_t primitive, uint64_t threshold);
bool ff_vp56_interpolate(uint64_t ctx, uint64_t b, uint64_t dst, uint64_t offset, uint64_t src,
                         uint64_t pos, uint64_t next, uint64_t stride, uint64_t mask, uint64_t filtered);
bool ff_vp56_inverse(uint64_t ctx, uint64_t b, uint64_t dst, uint64_t offset,
                     uint64_t stride, uint64_t primitive);
bool ff_vp56_clear_chroma(uint64_t ctx);
bool ff_vp56_motion_candidates(uint64_t state, uint64_t row, uint64_t column, uint64_t reference,
                               uint64_t *selector, uint64_t *first, uint64_t *second);
bool ff_vp56_motion_type(uint64_t state, uint64_t row, uint64_t column, uint64_t kind);
bool ff_vp56_motion_adjust(uint64_t state, uint64_t initial, uint64_t *adjusted);
bool ff_vp56_init_dsp(uint64_t context, uint64_t alpha);
bool ff_vp56_set_defaults(uint64_t context, uint64_t alpha, uint64_t direction, uint64_t first,
                          uint64_t second, uint64_t quantizer, uint64_t deblock);
bool ff_vp56_storage(uint64_t context, uint64_t *above, uint64_t *blocks, uint64_t *edge);
bool ff_vp56_release(uint64_t slot);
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
bool ff_vp56_picture_stage(uint64_t context, uint64_t *status);
bool ff_vp56_picture_pending(uint64_t context, uint64_t *pending);
bool ff_vp56_picture_unref(uint64_t context, uint64_t slot);
bool ff_vp56_picture_swap(uint64_t context, uint64_t first, uint64_t second);
bool ff_vp56_descriptor_slot(uint64_t context, uint64_t index, uint64_t *slot);
bool ff_vp56_descriptor_new(uint64_t *descriptor);
bool ff_vp56_descriptor_store(uint64_t slot, uint64_t descriptor);
bool ff_vp56_descriptor_free(uint64_t slot);
bool ff_vp56_read_prob(uint64_t context, uint64_t probability, uint64_t *bit);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vp56_vector_predictors(const uint8_t *grid, size_t grid_size,
                                 const uint8_t *offsets, size_t offsets_size,
                                 const uint8_t *owners, size_t owners_size,
                                 uint64_t width, uint64_t height, uint64_t row, uint64_t column,
                                 uint64_t reference, uint64_t stride, uint64_t type_at,
                                 uint64_t vector_at, uint64_t owner_stride, uint64_t prior_rank,
                                 uint8_t *candidates, size_t candidates_size,
                                 uint64_t *first_rank, uint64_t *context);
bool vive_vp56_context_init(uint64_t ctx, uint64_t flip, uint64_t alpha, uint64_t skip,
                            const uint8_t *zig, size_t zig_bytes, uint8_t *scan, size_t scan_bytes,
                            uint64_t count, uint64_t nomem, uint64_t *status);
bool vive_vp56_context_close(uint64_t ctx, uint64_t count);
bool vive_vp56_decode_motion(uint64_t state, const uint8_t *model, size_t model_bytes,
                             uint8_t *vectors, size_t vector_bytes, uint64_t row, uint64_t column,
                             uint64_t previous, uint64_t big, uint64_t *representative);
bool vive_vp56_conceal_motion(uint64_t state, uint8_t *vectors, size_t vector_bytes,
                         uint64_t row, uint64_t column, uint64_t *representative);
bool vive_vp56_predict_dc(const uint8_t *indices, size_t index_bytes, uint8_t *above, size_t above_bytes,
                     uint8_t *left, size_t left_bytes, uint8_t *previous, size_t previous_bytes,
                     uint8_t *coeffs, size_t coeff_bytes, uint64_t reference, uint64_t vp5, uint64_t scan,
                     uint64_t quant, uint64_t stride, uint64_t ref_at, uint64_t ref_size, uint64_t dc_at,
                     uint64_t big);
bool vive_vp56_run_plane(uint64_t ctx, uint64_t alpha, uint64_t key, uint64_t golden, uint8_t *blocks, size_t block_bytes,
                         uint64_t step, uint64_t type_offset, uint64_t cols, uint64_t rows, uint64_t flip,
                         uint64_t sy, uint64_t suv, uint64_t interlaced, uint64_t clean, uint64_t conceal,
                         uint64_t invalid, uint64_t *status);
bool vive_vp56_dequant(uint64_t quant, uint64_t previous, uint8_t *bounds, size_t bytes,
                       uint64_t packed, uint64_t lanes, uint64_t big, uint64_t *dc, uint64_t *ac);
bool vive_vp56_update_mb_types(uint64_t context, const uint8_t *defaults, size_t default_bytes,
                               uint8_t *stats, size_t stat_bytes, uint8_t *tree, size_t tree_bytes);
bool vive_vp56_decode_frame(uint64_t job, const uint8_t *packet, size_t size,
                            uint64_t color, uint64_t alpha, uint64_t packed, uint64_t decode,
                            uint64_t primary_filter, uint64_t alpha_filter, uint64_t invalid,
                            uint64_t nomem, uint64_t *status);
#endif
#endif
