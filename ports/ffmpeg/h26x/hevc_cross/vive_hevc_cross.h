/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_CROSS_H
#define VIVE_HEVC_CROSS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hevc_cross_begin(uint64_t job, uint64_t plane, uint64_t permitted, uint64_t coded,
                           uint64_t prediction, uint64_t inter_tag, uint64_t mode, uint64_t *active);
bool vive_hevc_cross_apply(uint8_t *luma, size_t luma_bytes, uint8_t *chroma,
                           size_t chroma_bytes, uint64_t scale, uint64_t add, uint64_t big, uint64_t component);
bool vive_hevc_coefficient_layout(uint64_t log_size, uint64_t x, uint64_t y, uint64_t stride,
                                  uint64_t hs, uint64_t vs, uint64_t pixel_shift,
                                  uint64_t *cells, uint64_t *offset, uint64_t *worker);
bool ff_vive_hevc_cross_contexts(uint64_t *magnitude, uint64_t *sign);
bool ff_vive_hevc_cross_bit(uint64_t job, uint64_t slot, uint64_t *bit);
bool ff_vive_hevc_cross_scale(uint64_t job, uint64_t scale);
#endif
