/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_RECTANGLE_H
#define VIVE_FFMPEG_RECTANGLE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ff_rectangle_fill(uint8_t *dst, size_t bytes, uint8_t *pattern, size_t pattern_bytes,
                            uint64_t start, uint64_t pitch, uint64_t width, uint64_t rows,
                            uint64_t unit, uint64_t value, uint64_t big_endian, uint64_t wide);
#endif
#endif
