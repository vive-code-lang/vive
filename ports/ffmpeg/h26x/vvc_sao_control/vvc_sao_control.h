/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_SAO_CONTROL_H
#define VIVE_VVC_SAO_CONTROL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "vvc_sao_pixels.h"

bool vive_vvc_sao_filter_ctu(uint64_t job, uint64_t x, uint64_t y);
bool vive_vvc_sao_save_edges(uint64_t job, uint64_t rx, uint64_t ry, uint64_t last_row);
bool vive_vvc_sao_virtual_boundary(const uint8_t *positions, size_t bytes, uint64_t enabled,
                                   uint64_t origin, uint64_t size, uint64_t big, uint64_t *boundary);

bool ff_vive_vvc_sao_picture(uint64_t handle, uint64_t *width, uint64_t *height,
        uint64_t *cols, uint64_t *rows, uint64_t *log_size, uint64_t *size,
        uint64_t *chroma, uint64_t *shift, uint64_t *maximum, uint64_t *padding);
bool ff_vive_vvc_sao_layout(uint64_t handle, uint64_t c, uint64_t *hs,
                            uint64_t *vs, uint64_t *stride);
bool ff_vive_vvc_sao_mode(uint64_t handle, uint64_t rs, uint64_t *kind, uint64_t *direction);
bool ff_vive_vvc_sao_restrictions(uint64_t handle, uint64_t *across_tiles, uint64_t *tiles,
        uint64_t *across_slices, uint64_t *subpics, uint64_t *across_subpics, uint64_t *virtuals);
bool ff_vive_vvc_sao_slice_index(uint64_t handle, uint64_t rs, uint64_t *slice);
bool ff_vive_vvc_sao_tile_start(uint64_t handle, uint64_t index, uint64_t vertical, uint64_t *start);
bool ff_vive_vvc_sao_subpicture(uint64_t handle, uint64_t *x, uint64_t *y,
                                uint64_t *width_minus1, uint64_t *height_minus1);
bool ff_vive_vvc_sao_virtual_at(uint64_t handle, uint64_t index, uint64_t vertical, uint64_t *boundary);
bool ff_vive_vvc_sao_save(uint64_t handle, uint64_t origin, uint64_t stride, uint64_t x,
                          uint64_t y, uint64_t w, uint64_t h, uint64_t rx, uint64_t ry, uint64_t top);
bool ff_vive_vvc_sao_prepare(uint64_t handle, uint64_t scratch, uint64_t pitch, uint64_t origin,
        uint64_t stride, uint64_t w, uint64_t h, uint64_t x, uint64_t y,
        uint64_t rx, uint64_t ry, uint64_t mask);
bool ff_vive_vvc_sao_band_dispatch(uint64_t handle, uint64_t slot, uint64_t origin,
                                   uint64_t stride, uint64_t w, uint64_t h);
bool ff_vive_vvc_sao_edge_dispatch(uint64_t handle, uint64_t slot, uint64_t origin,
                                   uint64_t stride, uint64_t scratch, uint64_t w, uint64_t h);
bool ff_vive_vvc_sao_restore_dispatch(uint64_t handle, uint64_t mode, uint64_t flags,
        uint64_t origin, uint64_t stride, uint64_t scratch, uint64_t pitch, uint64_t w, uint64_t h);
bool ff_vive_vvc_sao_restore_vb(uint64_t handle, uint64_t origin, uint64_t stride,
        uint64_t scratch, uint64_t pitch, uint64_t w, uint64_t h, uint64_t at, uint64_t vertical);
#endif
