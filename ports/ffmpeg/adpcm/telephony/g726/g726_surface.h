/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_G726_SURFACE_H
#define VIVE_FFMPEG_G726_SURFACE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_g726_reset(uint8_t *state, size_t state_bytes);
bool vive_g726_size(uint64_t count, uint64_t bits, uint64_t encoding,
                    uint64_t *result, uint64_t *tail);
bool vive_g726_decode(uint8_t *state, size_t state_bytes,
                      const uint8_t *src, size_t src_bytes, uint8_t *dst, size_t dst_bytes,
                      uint64_t bits, uint64_t little, uint64_t big);
bool vive_g726_encode(uint8_t *state, size_t state_bytes,
                      const uint8_t *src, size_t src_bytes, uint8_t *dst, size_t dst_bytes,
                      uint64_t bits, uint64_t little, uint64_t big);
#endif
#endif
