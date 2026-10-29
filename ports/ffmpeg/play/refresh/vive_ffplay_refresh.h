/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_REFRESH_H
#define VIVE_FFPLAY_REFRESH_H
#include <stdbool.h>
#include <stdint.h>

bool vive_play_refresh_schedule(uint64_t timer, uint64_t delay, uint64_t now,
                                uint64_t remaining, uint64_t *next_timer,
                                uint64_t *next_remaining, uint64_t *state);
bool vive_play_refresh_drop(uint64_t step, uint64_t policy, uint64_t video_master,
                            uint64_t now, uint64_t timer, uint64_t duration, uint64_t *drop);
#endif
