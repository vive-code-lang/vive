/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_V210_H
#define VIVE_V210_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_v210_packet_size(uint64_t width, uint64_t height, uint64_t *size);
bool vive_v210_min_packet(uint64_t width, uint64_t height, uint64_t stride, uint64_t *size);
bool vive_v210x_min_packet(uint64_t width, uint64_t height, uint64_t *size);
bool vive_v210_pack(const uint8_t *y, size_t yl, const uint8_t *u, size_t ul,
                    const uint8_t *v, size_t vl, uint8_t *dst, size_t dl,
                    uint64_t width, uint64_t sample_bytes, uint64_t big);
bool vive_v210_unpack(const uint8_t *src, size_t sl, uint8_t *y, size_t yl,
                      uint8_t *u, size_t ul, uint8_t *v, size_t vl,
                      uint64_t width, uint64_t phase, uint64_t extended, uint64_t big);
#endif
