/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MAP_OPTIONS_H
#define VIVE_FFMPEG_MAP_OPTIONS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool ffmap_count(uint64_t, uint64_t *);
bool ffmap_cursor(uint64_t, uint64_t);
bool ffmap_disable(uint64_t, uint64_t);
bool ffmap_discard(uint64_t, uint64_t, uint64_t *);
bool ffmap_fields(uint64_t, uint64_t);
bool ffmap_file(uint64_t, uint64_t *);
bool ffmap_finish(uint64_t);
bool ffmap_grow(uint64_t, uint64_t *);
bool ffmap_label(uint64_t, uint64_t *);
bool ffmap_label_fields(uint64_t);
bool ffmap_match(uint64_t, uint64_t, uint64_t *);
bool ffmap_message(uint64_t, uint64_t);
bool ffmap_old(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ffmap_parse(uint64_t, uint64_t *);
bool ffmap_streams(uint64_t, uint64_t *);
bool ffmap_view(uint64_t, uint64_t *, uint64_t *);
bool vive_ffmpeg_map_option(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t *result);
#endif
