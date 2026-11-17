/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP8_NATIVE_INTRA_ROOTS_H
#define VIVE_VP8_NATIVE_INTRA_ROOTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vp8_native_intra_edges(const uint8_t *modes, size_t modes_len, uint8_t *blocks, size_t blocks_len,
                                uint64_t luma, uint64_t chroma, uint64_t mx, uint64_t my, uint64_t width,
                                uint64_t *summary);
bool vive_vp8_native_intra_wide(uint8_t *plane, size_t bytes, uint64_t mode, uint64_t dim,
                               uint64_t start, uint64_t stride);
bool vive_vp8_native_intra_small(uint8_t *edge, size_t edge_len,
                                uint8_t *plane, size_t bytes, uint64_t mode, uint64_t start,
                                uint64_t stride, uint64_t missing, uint64_t right);
#endif
