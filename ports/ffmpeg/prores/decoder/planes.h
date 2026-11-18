/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_DECODER_PLANES_H
#define VIVE_PRORES_DECODER_PLANES_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Each view borrows storage owned by the current slice callback. */
bool vive_prores_render_slice(uint64_t job, const uint8_t *data, size_t size,
                             const uint8_t *luma, size_t luma_size,
                             const uint8_t *chroma, size_t chroma_size,
                             uint8_t *scaled_luma, size_t scaled_luma_size,
                             uint8_t *scaled_chroma, size_t scaled_chroma_size,
                             uint64_t mb_x, uint64_t mb_y, uint64_t mb_count,
                             uint64_t field, uint64_t first, uint64_t top,
                             uint64_t full, uint64_t ly, uint64_t cu, uint64_t cv,
                             uint64_t al, uint64_t gray, uint64_t alpha, uint64_t big);

bool ff_vive_pr_plane_clear(uint64_t job, uint64_t index);
bool ff_vive_pr_plane_dc(uint64_t job, uint64_t at, uint64_t size, uint64_t count);
bool ff_vive_pr_plane_ac(uint64_t job, uint64_t count);
bool ff_vive_pr_plane_put(uint64_t job, uint64_t plane, uint64_t offset, uint64_t stride,
                          uint64_t index);
bool ff_vive_pr_plane_alpha(uint64_t job, uint64_t at, uint64_t size,
                            uint64_t offset, uint64_t stride);
bool ff_vive_pr_plane_invalid(uint64_t job);

#endif
