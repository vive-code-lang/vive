/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MACE_H
#define VIVE_FFMPEG_MACE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mace_channels(uint64_t channels);
bool vive_mace_packet(uint64_t size, uint64_t channels, uint64_t mode3,
                      uint64_t *used, uint64_t *samples, uint64_t *tail);
bool vive_mace_plane(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                     uint8_t *state, size_t state_size, uint64_t channels,
                     uint64_t channel, uint64_t mode3);
#endif
#endif
