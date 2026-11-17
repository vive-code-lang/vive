/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_INPUT_SYNC_H
#define VIVE_FFMPEG_INPUT_SYNC_H
#include <stdbool.h>
#include <stdint.h>
bool ffis_add_offset(uint64_t, uint64_t);
bool ffis_count(uint64_t *);
bool ffis_effective(uint64_t, uint64_t);
bool ffis_format(uint64_t, uint64_t *, uint64_t *);
bool ffis_message(uint64_t, uint64_t, uint64_t, uint64_t);
bool ffis_offset(uint64_t, uint64_t);
bool ffis_stream(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ffis_timing(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ffmpeg_input_starts(uint64_t x0, uint64_t x1);
bool vive_ffmpeg_input_sync(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
#endif
