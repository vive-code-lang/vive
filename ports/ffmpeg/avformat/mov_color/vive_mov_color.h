/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MOV_COLOR_H
#define VIVE_FFMPEG_MOV_COLOR_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_colr_type(uint64_t job, uint64_t *status, uint64_t *fourcc);
bool ff_vive_colr_word(uint64_t job, uint64_t width, uint64_t *value);
bool ff_vive_colr_unknown(uint64_t job);
bool ff_vive_colr_stream_profile(uint64_t job, uint64_t size, uint64_t *address);
bool ff_vive_colr_free_profile(uint64_t job);
bool ff_vive_colr_item_profile(uint64_t job, uint64_t size, uint64_t *address);
bool ff_vive_colr_item_size(uint64_t job, uint64_t size);
bool ff_vive_colr_read_profile(uint64_t job, uint64_t address, uint64_t size, uint64_t *status);
bool ff_vive_colr_trace(uint64_t job, uint64_t event, uint64_t primaries, uint64_t transfer, uint64_t matrix);
bool ff_vive_colr_range(uint64_t job, uint64_t value);
bool ff_vive_colr_has_name(uint64_t table, uint64_t value, uint64_t *yes);
bool ff_vive_colr_set(uint64_t job, uint64_t primaries, uint64_t transfer, uint64_t matrix);
bool vive_mov_color_read(uint64_t job, uint64_t target, uint64_t size, uint64_t nomem, uint64_t *status);

bool ff_vive_colr_profile(uint64_t job, uint64_t *entry, uint64_t *size);
bool ff_vive_colr_emit_profile(uint64_t job, uint64_t entry);
bool ff_vive_colr_put(uint64_t job, uint64_t width, uint64_t word);
bool ff_vive_colr_tell(uint64_t job, uint64_t *pos);
bool ff_vive_colr_close(uint64_t job, uint64_t pos, uint64_t *size);
bool ff_vive_colr_write_log(uint64_t job, uint64_t inactive);
bool ff_vive_colr_valid_mode(uint64_t job);
bool vive_mov_color_select(uint64_t job, uint64_t mode, uint64_t force, uint64_t prefer, uint64_t primaries,
                           uint64_t transfer, uint64_t matrix, uint64_t *emit, uint64_t *favor);
bool vive_mov_color_write(uint64_t job, uint64_t mode, uint64_t prefer, uint64_t primaries, uint64_t transfer,
                          uint64_t matrix, uint64_t range, uint64_t *size);

#endif
