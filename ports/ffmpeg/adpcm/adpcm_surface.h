/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ADPCM_SURFACE_H
#define VIVE_FFMPEG_ADPCM_SURFACE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_yamaha_packet(uint64_t size, uint64_t channels, uint64_t planar,
                        uint64_t *samples, uint64_t *used);
bool vive_yamaha_plane(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                       uint64_t channels, uint64_t lane, uint64_t planar, uint64_t big,
                       uint64_t samples, uint64_t history, uint64_t step,
                       uint64_t *last, uint64_t *scale);
#endif
#endif
