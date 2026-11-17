/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_LJPEG_SCAN_H
#define VIVE_FFMPEG_LJPEG_SCAN_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "planar_vive.h"

bool ff_vive_jpeg_lossless_rgb_restart(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_jpeg_lossless_rgb_bits_left(uint64_t, uint64_t *);
bool ff_vive_jpeg_lossless_rgb_exhausted(uint64_t);
bool ff_vive_jpeg_lossless_rgb_delta(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_jpeg_lossless_rgb_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               const uint8_t *, size_t, uint64_t *);

bool vive_jpeg_lossless_rgb_layout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_jpeg_lossless_rgb_scan(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *);
bool vive_jpeg_lossless_packed_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t *);
#endif
