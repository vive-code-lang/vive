/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_BLOCK_H
#define VIVE_VP9_BLOCK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vp9_decode_leaf(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t);
bool ff_vive_vp9_begin_block(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_block_entropy(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_block_fields(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vp9_describe_block(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_block_coefficients(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_block_skipped(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_block_advance(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_block_destination(uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_reconstruct_block(uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_copy_visible(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_block_filters(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vp9_edge_masks(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vp9_clear_nnz(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t);
bool vive_vp9_mark_skipped(uint8_t *, size_t, uint8_t *, size_t);
bool vive_vp9_filter_level(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vp9_copy_overhang(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                            uint64_t);
#endif
