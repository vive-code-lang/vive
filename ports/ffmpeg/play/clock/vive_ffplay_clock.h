/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_CLOCK_H
#define VIVE_FFPLAY_CLOCK_H
#include <stdbool.h>
#include <stdint.h>
bool vive_play_clock_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_play_clock_set(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_play_clock_sync(uint64_t, uint64_t, uint64_t *);
bool vive_play_clock_master(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_play_target_delay(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_play_frame_duration(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
