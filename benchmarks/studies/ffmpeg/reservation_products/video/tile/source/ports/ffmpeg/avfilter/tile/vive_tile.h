/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_TILE_H
#define VIVE_FFMPEG_TILE_H
#include <stdbool.h>
#include <stdint.h>
bool vive_tile_options(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_tile_axis(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_tile_position(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_tile_accept(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_tile_finish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_tile_close(uint64_t);
bool ff_vive_tile_prepare(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_tile_views(uint64_t, uint64_t, uint64_t);
bool vive_tile_access(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_tile_region(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_tile_fill(uint64_t, uint64_t, uint64_t);
bool ff_vive_tile_copy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_tile_advance(uint64_t, uint64_t);
bool ff_vive_tile_take(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tile_release(uint64_t);
bool ff_vive_tile_submit(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
