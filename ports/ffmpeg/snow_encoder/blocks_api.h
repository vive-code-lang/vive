/* SPDX-License-Identifier: LGPL-2.1-or-later */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vseb_code(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vseb_node(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vseb_overflow(uint64_t);
bool vseb_refine(uint64_t);
bool vseb_room(uint64_t, uint64_t *);
bool vseb_search(uint64_t, uint64_t, uint64_t);
bool vseb_set_node(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vseb_wire(uint64_t, uint64_t, uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_snow_encode_tree(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t);
bool vive_snow_encode_blocks(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
