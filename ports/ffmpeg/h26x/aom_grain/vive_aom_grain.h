/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AOM_GRAIN_H
#define VIVE_FFMPEG_AOM_GRAIN_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "compose_abi.h"

bool vive_aom_grain_row(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size,
                        const uint8_t *luma, size_t luma_size, const uint8_t *scaling, size_t scaling_size,
                        const uint8_t *grain, size_t grain_size, uint64_t origin, uint64_t target,
                        uint64_t luma_origin, uint64_t pitch, uint64_t luma_pitch, uint64_t width,
                        uint64_t height, uint64_t row, uint64_t plane, uint64_t sx, uint64_t sy,
                        uint64_t depth, uint64_t big, uint64_t seed, uint64_t overlap, uint64_t restricted,
                        uint64_t identity, uint64_t from_y, uint64_t uv_mult, uint64_t uv_luma,
                        uint64_t uv_offset, uint64_t shift);
bool vive_aom_grain_edge(uint8_t *luma, size_t size, uint64_t origin, uint64_t pitch,
                         uint64_t width, uint64_t height, uint64_t depth, uint64_t big);
bool vive_aom_grain_stripe(uint64_t job, uint64_t width, uint64_t height, uint64_t row,
                           uint64_t sx, uint64_t sy, uint64_t y, uint64_t u, uint64_t v, uint64_t from_y);
bool ff_vive_aom_grain_plane(uint64_t job, uint64_t plane, uint64_t table, uint64_t row,
                             uint64_t width, uint64_t height, uint64_t sx, uint64_t sy);
bool ff_vive_aom_pad_luma(uint64_t job, uint64_t row, uint64_t width, uint64_t height, uint64_t sy);

#endif
