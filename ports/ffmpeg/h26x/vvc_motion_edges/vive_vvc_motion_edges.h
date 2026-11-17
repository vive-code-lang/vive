/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VVC_MOTION_EDGES_H
#define VIVE_FFMPEG_VVC_MOTION_EDGES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_motion_edges(uint8_t *plan, size_t plan_bytes,
                           const uint8_t *xs, size_t xs_bytes, const uint8_t *ys, size_t ys_bytes,
                           const uint8_t *widths, size_t widths_bytes, const uint8_t *heights, size_t heights_bytes,
                           uint64_t index, uint64_t hs, uint64_t vs, uint64_t min_cb, uint64_t pic_width,
                           uint64_t wrap_offset, uint64_t reference_ps, uint64_t current_ps, uint64_t edge_pitch,
                           uint64_t stride, uint64_t sb_x, uint64_t sb_y, uint64_t x, uint64_t y,
                           uint64_t w, uint64_t h, uint64_t wrap_enabled, uint64_t before, uint64_t after,
                           uint64_t big, uint64_t *copies, uint64_t *offset, uint64_t *new_stride);
#endif
