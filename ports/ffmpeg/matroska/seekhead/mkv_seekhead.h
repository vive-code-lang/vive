/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_SEEKHEAD_H
#define VIVE_MKV_SEEKHEAD_H
#include <stdbool.h>
#include <stdint.h>

bool vive_mkv_seekhead_execute(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_mkv_seekhead_cues(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_mkv_seekhead_entries(uint64_t);

bool ff_vive_mkv_seekhead_broken(uint64_t);
bool ff_vive_mkv_seekhead_coordinate(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_seekhead_cursor(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_seekhead_depth(uint64_t, uint64_t *);
bool ff_vive_mkv_seekhead_find(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_seekhead_ignore(uint64_t, uint64_t *);
bool ff_vive_mkv_seekhead_index(uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_seekhead_index_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_seekhead_index_row(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_seekhead_jump(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_seekhead_level_row(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_seekhead_level_size(uint64_t, uint64_t *);
bool ff_vive_mkv_seekhead_log(uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_seekhead_open(uint64_t);
bool ff_vive_mkv_seekhead_parse(uint64_t, uint64_t *);
bool ff_vive_mkv_seekhead_parsed(uint64_t);
bool ff_vive_mkv_seekhead_restore(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_seekhead_row(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_seekhead_save(uint64_t, uint64_t);
bool ff_vive_mkv_seekhead_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_seekhead_track(uint64_t, uint64_t, uint64_t *);
#endif
