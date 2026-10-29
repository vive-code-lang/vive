/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_EIGHTBPS_H
#define VIVE_EIGHTBPS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_eightbps_layout(uint64_t depth, uint64_t pal, uint64_t gbr, uint64_t alpha,
                          uint8_t *map, size_t n, uint64_t *planes, uint64_t *format);
bool vive_eightbps_plane(const uint8_t *packet, size_t n, uint8_t *buffer, size_t size,
                         uint64_t origin, uint64_t stride, uint64_t height, uint64_t plane,
                         uint64_t start, uint64_t *next);
bool vive_eightbps_owned_plane(const uint8_t *empty, size_t unused, uint8_t *buffer, size_t size, uint64_t offset, uint64_t packet_size,
                               uint64_t begin, uint64_t capacity, uint64_t origin, uint64_t stride,
                               uint64_t height, uint64_t plane, uint64_t start, uint64_t *next);
bool vive_eightbps_palette(const uint8_t *src, size_t n, uint8_t *dst, size_t capacity);
bool vive_eightbps_frame(uint64_t job, uint64_t size, uint64_t width, uint64_t height,
                         uint64_t planes, uint64_t depth, uint64_t invalid, uint64_t *result);
#endif
bool ff_vive_eightbps_buffer(uint64_t job, uint64_t *status);
bool ff_vive_eightbps_plane(uint64_t job, uint64_t plane, uint64_t pos, uint64_t *next);
bool ff_vive_eightbps_palette(uint64_t job);
#endif
