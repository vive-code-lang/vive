/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_G722_SURFACE_H
#define VIVE_FFMPEG_G722_SURFACE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_g722_settings(uint64_t frame, uint64_t depth, uint64_t *count,
                        uint64_t *trellis, uint64_t *bytes);
bool vive_g722_init(uint8_t *state, size_t state_size);
bool vive_g722_decode(const uint8_t *src, size_t src_size,
                      uint8_t *dst, size_t dst_size,
                      uint8_t *state, size_t state_size, uint64_t bits, uint64_t big);
bool vive_g722_encode(const uint8_t *src, size_t src_size,
                      uint8_t *dst, size_t dst_size,
                      uint8_t *state, size_t state_size, uint64_t big);
bool vive_g722_trellis(const uint8_t *src, size_t src_size,
                       uint8_t *dst, size_t dst_size,
                       uint8_t *state, size_t state_size,
                       uint8_t *work, size_t work_size, uint64_t depth, uint64_t big);
#endif
#endif
