/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_WALK_H
#define VIVE_VP9_WALK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_vp9_tile_bounds(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_vp9_superblock(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_partition_neighbors(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vp9_partition_decide(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_partition_recorded(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vp9_partition_block(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
