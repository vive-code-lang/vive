/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_READ_PAUSE_H
#define VIVE_FFPLAY_READ_PAUSE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_play_pause_match(const uint8_t *text, size_t size, uint64_t url, uint64_t *matched);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_play_read_pause(uint64_t frame, uint64_t current, uint64_t previous, uint64_t *defer);
#endif

bool vive_ffplay_pause_remember(uint64_t frame);
bool vive_ffplay_pause_paused(uint64_t frame);
bool vive_ffplay_pause_read(uint64_t frame);
bool vive_ffplay_pause_play(uint64_t frame);
bool vive_ffplay_pause_can_wait(uint64_t frame);
bool vive_ffplay_pause_rtsp(uint64_t frame);
bool vive_ffplay_pause_mmsh(uint64_t frame);
bool vive_ffplay_pause_delay(uint64_t frame);
#endif
