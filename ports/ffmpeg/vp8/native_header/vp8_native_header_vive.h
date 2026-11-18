/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP8_NATIVE_HEADER_H
#define VIVE_VP8_NATIVE_HEADER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vp8_native_frame_tag(const uint8_t *src, size_t size, uint64_t *fields, uint64_t *detail);
bool vive_vp8_native_header_start(const uint8_t *src, size_t padded_size, uint64_t logical_size,
                                 uint64_t key, uint64_t previous_code, uint64_t *range, uint64_t *progress);
bool vive_vp8_native_header_finish(const uint8_t *src, size_t size, uint64_t high, uint64_t count,
                                  uint64_t code, uint64_t *range, uint64_t *progress, uint64_t *hardware);
bool vive_vp8_native_picture_control(const uint8_t *src, size_t size, uint8_t *segments, size_t segments_size,
                                    uint8_t *probs, size_t prob_size, uint8_t *filter, size_t filter_size,
                                    uint8_t *deltas, size_t deltas_size, uint64_t high, uint64_t count,
                                    uint64_t code, uint64_t *range, uint64_t *progress);
bool vive_vp8_native_partitions(const uint8_t *header, size_t header_size, const uint8_t *packet,
                               size_t padded_size, uint8_t *plan, size_t plan_size, uint64_t high,
                               uint64_t count, uint64_t code, uint64_t logical_size,
                               uint64_t *range, uint64_t *progress);
bool vive_vp8_native_quant_refs(const uint8_t *src, size_t size, const uint8_t *segments, size_t seg_size,
                               uint8_t *quant, size_t quant_size, uint8_t *matrix, size_t matrix_size,
                               uint8_t *biases, size_t biases_size, uint64_t high, uint64_t count,
                               uint64_t code, uint64_t key, uint64_t big, uint64_t *range, uint64_t *progress);
bool vive_vp8_native_entropy_reset(uint8_t *tokens, size_t tokens_size, uint8_t *y, size_t y_size,
                                   uint8_t *uv, size_t uv_size, uint8_t *mvc, size_t mvc_size);
bool vive_vp8_native_entropy(const uint8_t *src, size_t src_size, uint8_t *tokens, size_t token_size,
                             uint8_t *y, size_t y_size, uint8_t *uv, size_t uv_size,
                             uint8_t *mvc, size_t mvc_size, uint64_t high, uint64_t count, uint64_t code,
                             uint64_t key, uint64_t old, uint64_t *range, uint64_t *progress);
#endif
