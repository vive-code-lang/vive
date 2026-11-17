/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_FRAME_H
#define VIVE_VP9_FRAME_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_vp9_frame_parameters(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                               uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                               uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vp9_frame_prefix(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                           uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *);

bool vive_vp9_tile_geometry(const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_vp9_reference_scales(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_vp9_reset_contexts(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vp9_partition_bounds(const uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_vp9_prepare_tiles(uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
