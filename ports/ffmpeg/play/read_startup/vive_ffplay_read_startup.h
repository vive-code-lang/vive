/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_READ_STARTUP_H
#define VIVE_FFPLAY_READ_STARTUP_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_play_start_match(const uint8_t *text, size_t size, uint64_t url, uint64_t *live);
bool vive_play_start_target(uint64_t requested, uint64_t origin, uint64_t *seek, uint64_t *target);
bool vive_play_start_buffer(uint64_t setting, uint64_t live, uint64_t *result);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_play_read_presentation(uint64_t frame);
#endif
bool vive_ffplay_start_have_title(uint64_t frame);
bool vive_ffplay_start_find_title(uint64_t frame);
bool vive_ffplay_start_format_title(uint64_t frame, uint64_t *address);
bool vive_ffplay_start_title(uint64_t address);
bool vive_ffplay_start_seek_target(uint64_t frame, uint64_t *target);
bool vive_ffplay_start_seek(uint64_t frame, uint64_t target);
bool vive_ffplay_start_warn(uint64_t frame, uint64_t target);
bool vive_ffplay_start_name(uint64_t frame);
bool vive_ffplay_start_url(uint64_t frame);
bool vive_ffplay_start_realtime(uint64_t frame, uint64_t live);
bool vive_ffplay_start_status(uint64_t frame);
bool vive_ffplay_start_dump(uint64_t frame);

#endif
