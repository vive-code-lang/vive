/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_KS_CONFIG_API_H
#define VIVE_PRORES_KS_CONFIG_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_prores_ks_config_format(uint64_t mps, uint64_t requested, uint64_t alpha_bits,
                                 uint64_t has_alpha, uint64_t subsampled, uint64_t *status,
                                 uint64_t *profile, uint64_t *alpha, uint64_t *notices);
bool vive_prores_ks_config_layout(uint64_t width, uint64_t height, uint64_t interlaced,
                                 uint64_t mps, uint64_t alpha, uint64_t is_422,
                                 uint64_t profile, uint64_t matrix, uint64_t *columns,
                                 uint64_t *rows, uint64_t *across, uint64_t *slices,
                                 uint64_t *pictures, uint64_t *planes, uint64_t *factor,
                                 uint64_t *luma_matrix, uint64_t *chroma_matrix);
bool vive_prores_ks_config_budget(const uint8_t *luma, size_t luma_size,
                                 const uint8_t *chroma, size_t chroma_size,
                                 uint8_t *luma_quants, size_t luma_extent,
                                 uint8_t *chroma_quants, size_t chroma_extent,
                                 uint64_t big, uint64_t vendor_bytes, uint64_t quality,
                                 uint64_t qp_unit, uint64_t offered_rate, uint64_t profile,
                                 uint64_t factor, uint64_t alpha, uint64_t mps,
                                 uint64_t columns, uint64_t rows, uint64_t slices,
                                 uint64_t pictures, uint64_t *status, uint64_t *forced,
                                 uint64_t *rate, uint64_t *upper);
#endif
