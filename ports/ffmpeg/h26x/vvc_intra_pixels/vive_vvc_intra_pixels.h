/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VVC_INTRA_PIXELS_H
#define VIVE_FFMPEG_VVC_INTRA_PIXELS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_intra_line(uint8_t *dst, size_t dst_bytes, const uint8_t *boundary, size_t boundary_bytes,
                         uint64_t w, uint64_t h, uint64_t stride, uint64_t origin, uint64_t depth, uint64_t big,
                         uint64_t vertical);
bool vive_vvc_intra_planar(uint8_t *dst, size_t dst_bytes, const uint8_t *top, size_t top_bytes,
                           const uint8_t *left, size_t left_bytes, uint64_t w, uint64_t h, uint64_t stride,
                           uint64_t origin, uint64_t depth, uint64_t big);
bool vive_vvc_intra_dc(uint8_t *dst, size_t dst_bytes, const uint8_t *top, size_t top_bytes, const uint8_t *left,
                       size_t left_bytes, uint64_t w, uint64_t h, uint64_t stride, uint64_t origin, uint64_t depth,
                       uint64_t big);

bool vive_vvc_intra_angular(uint8_t *dst, size_t dst_bytes, const uint8_t *edge, size_t edge_bytes,
                            const uint8_t *side, size_t side_bytes, const uint8_t *table, size_t table_bytes,
                            uint64_t w, uint64_t h, uint64_t stride, uint64_t origin, uint64_t main_low,
                            uint64_t side_low, uint64_t depth, uint64_t big, uint64_t vertical, uint64_t chroma,
                            uint64_t filter, uint64_t ref, uint64_t angle, uint64_t inverse, uint64_t scale,
                            uint64_t pdpc);
bool vive_vvc_intra_angular_support(uint64_t w, uint64_t h, uint64_t mode, uint64_t ref, uint64_t vertical,
                                    uint64_t chroma, uint64_t filter, uint64_t pdpc, uint64_t *step,
                                    uint64_t *inverse, uint64_t *scale, uint64_t *main_low, uint64_t *main_size,
                                    uint64_t *side_low, uint64_t *side_size);

bool vive_vvc_intra_mip(uint8_t *dst, size_t dst_bytes, uint8_t *work, size_t work_bytes, const uint8_t *top,
                        size_t top_bytes, const uint8_t *left, size_t left_bytes, const uint8_t *matrix,
                        size_t matrix_bytes, uint64_t w, uint64_t h, uint64_t stride, uint64_t origin,
                        uint64_t depth, uint64_t big, uint64_t size_class, uint64_t transpose);
bool vive_vvc_intra_mip_address(uint64_t size, uint64_t mode, uint64_t *bank, uint64_t *offset);
bool vive_vvc_intra_mip_source(uint64_t w, uint64_t h, uint64_t *size_class, uint64_t *bytes);

#endif
