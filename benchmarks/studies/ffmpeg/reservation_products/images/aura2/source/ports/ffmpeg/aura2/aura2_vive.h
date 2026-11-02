/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AURA2_H
#define VIVE_FFMPEG_AURA2_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_aura2_width(uint64_t width);
bool vive_aura2_layout(uint64_t width, uint64_t height, uint64_t size, uint64_t available,
                       uint64_t *expected, uint64_t *chroma);
bool vive_aura2_plane(uint64_t extent, uint64_t offset, uint64_t pitch, uint64_t width, uint64_t rows,
                      uint64_t base, uint64_t packet, uint64_t readable, uint64_t *low, uint64_t *step);
bool vive_aura2_disjoint(uint64_t left, uint64_t lwidth, uint64_t lpitch, uint64_t right,
                         uint64_t rwidth, uint64_t rpitch, uint64_t rows);
bool vive_aura2_row(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                    uint64_t width, uint64_t height, uint64_t line);
#endif
#endif
