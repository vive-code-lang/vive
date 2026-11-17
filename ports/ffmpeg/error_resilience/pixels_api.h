/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ER_PIXELS_API_H
#define VIVE_FFMPEG_ER_PIXELS_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_er_put_dc_plane(const uint8_t *dc, size_t dc_bytes, uint8_t *dst, size_t dst_bytes,
                          uint64_t origin, uint64_t stride, uint64_t dc_stride,
                          uint64_t mb_x, uint64_t mb_y, uint64_t luma, uint64_t big);
bool vive_er_filter181(uint8_t *dc, size_t dc_bytes, uint64_t origin, uint64_t stride,
                       uint64_t width, uint64_t height, uint64_t big);
bool vive_er_guess_dc(uint8_t *dc, size_t dc_bytes, const uint8_t *errors, size_t error_bytes,
                      const uint8_t *types, size_t type_bytes, uint8_t *colors, size_t color_bytes,
                      uint8_t *distances, size_t distance_bytes, uint64_t width, uint64_t height,
                      uint64_t stride, uint64_t mb_stride, uint64_t luma, uint64_t big);
bool vive_er_block_filter(uint8_t *dst, size_t dst_bytes, const uint8_t *errors, size_t error_bytes,
                          const uint8_t *types, size_t type_bytes, const uint8_t *motion,
                          size_t motion_bytes, uint64_t origin, uint64_t stride, uint64_t width,
                          uint64_t height, uint64_t mb_stride, uint64_t mv_step, uint64_t mv_stride,
                          uint64_t luma, uint64_t vertical, uint64_t big);
#endif
#endif
