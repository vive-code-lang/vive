/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_SYNTAX_TILES_API_H
#define VIVE_AV1_SYNTAX_TILES_API_H
#include "cbs_instance.h"

bool VIVE_CBS_ROOT(av1_syntax_set_frame_refs)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_superres)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_frame_size)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_render_size)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_frame_size_with_refs)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_interpolation)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_tile_info)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_tile_group)(uint64_t, uint64_t *);

#define AV1_TILE_CLOCK VIVE_CBS_HOST(av1_tiles_clock)
bool AV1_TILE_CLOCK(uint64_t, uint64_t *, uint64_t *, uint64_t *);
#define AV1_TILE_REF_ORDER VIVE_CBS_HOST(av1_tiles_ref_order)
bool AV1_TILE_REF_ORDER(uint64_t, uint64_t, uint64_t *);
#define AV1_TILE_SIZE_LIMITS VIVE_CBS_HOST(av1_tiles_size_limits)
bool AV1_TILE_SIZE_LIMITS(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#define AV1_TILE_SHAPE VIVE_CBS_HOST(av1_tiles_shape)
bool AV1_TILE_SHAPE(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#define AV1_TILE_PICTURE VIVE_CBS_HOST(av1_tiles_picture)
bool AV1_TILE_PICTURE(uint64_t, uint64_t, uint64_t);
#define AV1_TILE_SUPERRES VIVE_CBS_HOST(av1_tiles_superres)
bool AV1_TILE_SUPERRES(uint64_t, uint64_t, uint64_t);
#define AV1_TILE_RENDER VIVE_CBS_HOST(av1_tiles_render)
bool AV1_TILE_RENDER(uint64_t, uint64_t, uint64_t);
#define AV1_TILE_REF_SHAPE VIVE_CBS_HOST(av1_tiles_ref_shape)
bool AV1_TILE_REF_SHAPE(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#define AV1_TILE_SET_GRID VIVE_CBS_HOST(av1_tiles_set_grid)
bool AV1_TILE_SET_GRID(uint64_t, uint64_t, uint64_t);
#define AV1_TILE_GRID VIVE_CBS_HOST(av1_tiles_grid)
bool AV1_TILE_GRID(uint64_t, uint64_t *, uint64_t *, uint64_t *);
#define AV1_TILE_NEXT VIVE_CBS_HOST(av1_tiles_next)
bool AV1_TILE_NEXT(uint64_t, uint64_t);
#endif
