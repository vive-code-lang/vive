/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_DECODE_CACHE_H
#define VIVE_FFMPEG_AVC_DECODE_CACHE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "motion_api.h"

bool vive_avc_decode_neighbours(const uint8_t *kinds, size_t kind_size,
                                const uint8_t *slices, size_t slice_size,
                                uint8_t *result, size_t result_size,
                                uint64_t xy, uint64_t stride, uint64_t field, uint64_t mbaff,
                                uint64_t odd, uint64_t kind, uint64_t slice, uint64_t big);

bool vive_avc_decode_edges(const uint8_t *kinds, size_t kind_size,
                           const uint8_t *map, size_t map_size,
                           const uint8_t *history, size_t history_size,
                           const uint8_t *counts, size_t counts_size,
                           const uint8_t *patterns, size_t patterns_size,
                           const uint8_t *block, size_t block_size,
                           uint8_t *cache, size_t cache_size, uint8_t *nz, size_t nz_size,
                           uint64_t stride, uint64_t kind, uint64_t top, uint64_t upper,
                           uint64_t lower, uint64_t corner_kind, uint64_t top_kind,
                           uint64_t right_kind, uint64_t upper_kind, uint64_t lower_kind,
                           uint64_t constrained, uint64_t cabac, uint64_t chroma, uint64_t y_shift,
                           uint64_t spatial, uint64_t big, uint64_t *masks, uint64_t *pattern,
                           uint64_t *actions);
#endif
