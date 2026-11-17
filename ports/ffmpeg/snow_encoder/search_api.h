/* SPDX-License-Identifier: LGPL-2.1-or-later */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vseb_code(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vseb_node(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vseb_set_node(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vses_checkpoint(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vses_child(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vses_commit(uint64_t, uint64_t);
bool vses_counter(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vses_intra(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vses_motion(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vses_scene(uint64_t, uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_snow_search_tree(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint64_t *);
#endif
