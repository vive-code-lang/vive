/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ANLMDN_DISTANCE_H
#define VIVE_FFMPEG_ANLMDN_DISTANCE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* The two input views may overlap. Distances and cache positions are in samples. */
bool vive_anlmdn_distance(const uint8_t *samples, size_t bytes, uint64_t left, uint64_t right,
                          uint64_t radius, uint64_t sse, uint64_t big, uint64_t *bits);
bool vive_anlmdn_distance_windows(const uint8_t *a, size_t a_bytes, const uint8_t *b, size_t b_bytes,
                                  uint64_t count, uint64_t sse, uint64_t big, uint64_t *bits);
bool vive_anlmdn_cache(const uint8_t *samples, size_t bytes, uint8_t *cache, size_t cache_bytes,
                       uint64_t start, uint64_t count, uint64_t radius, uint64_t i, uint64_t j,
                       uint64_t big);
#endif
