/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ADPCM_EA_H
#define VIVE_FFMPEG_ADPCM_EA_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ea_packet(const uint8_t *src, size_t size, uint64_t mode, uint64_t channels,
                    uint64_t *allocation, uint64_t *samples, uint64_t *consumed);
bool vive_ea_packed(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                    uint64_t mode, uint64_t channels, uint64_t lane, uint64_t big,
                    uint64_t samples, uint64_t history, uint64_t prior,
                    uint64_t *last, uint64_t *older);
bool vive_ea_r_plane(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                     uint64_t mode, uint64_t channels, uint64_t lane, uint64_t big,
                     uint64_t samples, uint64_t history, uint64_t prior,
                     uint64_t *last, uint64_t *older);
bool vive_ea_xas_plane(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                       uint64_t lane, uint64_t big);
#endif
#endif
