/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP6_MODELS_H
#define VIVE_VP6_MODELS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vp6_filter_diag4(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size,
                           uint8_t *scratch, size_t scratch_size,
                           uint64_t first, uint64_t output, uint64_t stride,
                           uint64_t h0, uint64_t h1, uint64_t h2, uint64_t h3,
                           uint64_t v0, uint64_t v1, uint64_t v2, uint64_t v3);
bool vive_vp6_filter_hv4(const uint8_t *source, size_t source_size,
                         uint8_t *destination, size_t destination_size,
                         uint64_t first, uint64_t output, uint64_t stride, uint64_t delta,
                         uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3);
bool vive_vp6_filter_motion(uint64_t source, uint64_t first, uint64_t second, uint64_t stride,
                            uint64_t vx, uint64_t vy, uint64_t mask, uint64_t luma,
                            uint64_t mode, uint64_t maximum, uint64_t threshold, uint64_t flip,
                            uint64_t *plan);
bool vive_vp6_range_coefficients(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t,
                                 const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                 const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                 const uint8_t *, size_t, const uint8_t *, size_t);
bool vive_vp6_huff_coefficients(uint64_t, uint8_t *, size_t, const uint8_t *, size_t,
                                const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_vp6_huff_weights(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t,
                           uint8_t *, size_t, uint64_t, uint64_t);
bool vive_vp6_huff_compare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vp6_coefficient_order(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                uint8_t *, size_t, uint64_t);
bool vive_vp6_default_models(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                              uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                              uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t);
bool vive_vp6_vector_models(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint8_t *, size_t);
bool vive_vp6_vector_adjustment(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t,
                                const uint8_t *, size_t, const uint8_t *, size_t,
                                const uint8_t *, size_t, const uint8_t *, size_t,
                                uint64_t *, uint64_t *);
bool vive_vp6_coeff_models(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                           uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                           uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           uint64_t *);
#endif
bool ff_vp6_filter_row(uint64_t source, uint64_t offset, uint64_t *pixels);
bool ff_vp6_huff_read_code(uint64_t context, uint64_t plane, uint64_t kind, uint64_t group,
                           uint64_t index, uint64_t *code);
bool ff_vp6_huff_read_run(uint64_t context, uint64_t band, uint64_t *code);
bool ff_vp6_huff_read_bit(uint64_t context, uint64_t *value);
bool ff_vp6_huff_read_bits(uint64_t context, uint64_t width, uint64_t *value);
bool ff_vp6_range_tree(uint64_t context, uint64_t run, uint64_t row, uint64_t *value);
bool ff_vp6_range_neighbors(uint64_t context, uint64_t block, uint64_t *left, uint64_t *above);
bool ff_vp6_range_finish(uint64_t context, uint64_t block, uint64_t selector);
bool ff_vp6_huff_store_level(uint64_t context, uint64_t block, uint64_t index,
                             uint64_t position, uint64_t level);
bool ff_vp6_refresh_order(uint64_t context);
bool ff_vp6_huff_dc(uint64_t context, uint64_t plane, uint64_t *status);
bool ff_vp6_huff_run(uint64_t context, uint64_t plane, uint64_t *status);
bool ff_vp6_huff_ac(uint64_t context, uint64_t plane, uint64_t kind, uint64_t group, uint64_t *status);
bool ff_vp6_vector_bit(uint64_t coder, uint64_t threshold, uint64_t *bit);
bool ff_vp6_vector_short(uint64_t context, uint64_t axis, uint64_t *value);
bool ff_vp6_model_probability(uint64_t coder, uint64_t threshold, uint64_t *bit);
bool ff_vp6_model_bits(uint64_t coder, uint64_t width, uint64_t *value);
#endif
