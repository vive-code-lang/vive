/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP8_TOKENS_H
#define VIVE_VP8_TOKENS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vp8_native_mb_header(const uint8_t *src, size_t src_size,
                               uint8_t *modes, size_t modes_size, uint8_t *top, size_t top_size,
                               uint8_t *left, size_t left_size, uint64_t high, uint64_t count,
                               uint64_t code, uint64_t flags, uint64_t current, uint64_t previous,
                               uint64_t top_word, uint64_t segment_probs, uint64_t probabilities,
                               uint64_t y_probs, uint64_t uv_probs, uint64_t *range, uint64_t *progress);

bool vive_vp8_native_inter_mvs(const uint8_t *src, size_t src_size,
                               const uint8_t *probabilities, size_t probabilities_size,
                               const uint8_t *sign_bias, size_t sign_bias_size,
                               const uint8_t *top_vectors, size_t top_size,
                               const uint8_t *left_vectors, size_t left_size,
                               uint8_t *dst, size_t dst_size, uint64_t high, uint64_t count,
                               uint64_t code, uint64_t ref, uint64_t top, uint64_t left, uint64_t corner,
                               uint64_t top_partition, uint64_t left_partition, uint64_t min_x, uint64_t max_x,
                               uint64_t min_y, uint64_t max_y, uint64_t big_endian,
                               uint64_t *range, uint64_t *progress);

bool vive_vp8_native_mb_coefficients(const uint8_t *src, size_t src_size,
                                     const uint8_t *probs, size_t probs_size,
                                     uint8_t *blocks, size_t blocks_size, uint8_t *y2, size_t y2_size,
                                     uint8_t *cache, size_t cache_size, uint8_t *top, size_t top_size,
                                     uint8_t *left, size_t left_size, uint64_t high, uint64_t count,
                                     uint64_t code, uint64_t mode, uint64_t y2q, uint64_t yq,
                                     uint64_t uvq, uint64_t big, uint64_t *range, uint64_t *progress);
#endif
