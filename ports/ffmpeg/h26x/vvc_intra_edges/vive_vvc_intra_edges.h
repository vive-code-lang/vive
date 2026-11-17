/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VVC_INTRA_EDGES_H
#define VIVE_FFMPEG_VVC_INTRA_EDGES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_edge_shape(uint64_t w, uint64_t h, uint64_t chroma, uint64_t mip, uint64_t mode,
                         uint64_t ref, uint64_t pdpc, uint64_t isp, uint64_t cbw, uint64_t cbh,
                         uint64_t *left_count, uint64_t *top_count, uint64_t *smooth,
                         uint64_t *keep_last, uint64_t *interpolation);
bool vive_vvc_edge_collect(uint8_t *left, size_t left_bytes, uint8_t *top, size_t top_bytes,
                           const uint8_t *frame, size_t frame_bytes, const uint8_t *areas, size_t area_bytes,
                           uint64_t base, uint64_t origin, uint64_t stride, uint64_t depth, uint64_t big,
                           uint64_t x, uint64_t y, uint64_t ref, uint64_t left_size, uint64_t top_size,
                           uint64_t corner, uint64_t hs, uint64_t vs, uint64_t ctb, uint64_t cu_x,
                           uint64_t cu_y, uint64_t pic_w, uint64_t pic_h, uint64_t tile,
                           uint64_t up_ctb, uint64_t left_ctb, uint64_t wpp);
bool vive_vvc_edge_angular(uint8_t *left, size_t left_bytes, uint8_t *top, size_t top_bytes,
                           uint64_t base, uint64_t w, uint64_t h, uint64_t mode, uint64_t ref,
                           uint64_t mip, uint64_t left_size, uint64_t top_size, uint64_t depth, uint64_t big);
#endif
