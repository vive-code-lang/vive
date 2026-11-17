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
bool vive_play_clock_sample(uint64_t clock, uint64_t *pts);
bool vive_play_clock_follow(uint64_t destination, uint64_t source);
bool vive_play_clock_stamp(uint64_t clock, uint64_t pts, uint64_t serial);
bool vive_play_clock_speed(uint64_t clock, uint64_t speed);
bool vive_play_clock_initialize(uint64_t clock, uint64_t queue_serial);
bool vive_play_clock_adjust(uint64_t state, uint64_t delay, uint64_t audio, uint64_t video, uint64_t external, uint64_t *adjusted);
bool vive_play_clock_master_value(uint64_t mode, uint64_t audio, uint64_t video, uint64_t external, uint64_t *pts);
bool vive_play_clock_video_pts(uint64_t video, uint64_t external, uint64_t pts, uint64_t serial);
bool ffplay_clock_state_ticks(uint64_t *);
bool ffplay_clock_state_set_at(uint64_t, uint64_t, uint64_t, uint64_t);
bool ffplay_clock_state_generations(uint64_t, uint64_t *, uint64_t *);
bool ffplay_clock_state_paused(uint64_t, uint64_t *);
bool ffplay_clock_state_position(uint64_t, uint64_t *);
bool ffplay_clock_state_running(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ffplay_clock_state_serial(uint64_t, uint64_t *);
bool ffplay_clock_state_speed(uint64_t, uint64_t);
bool ffplay_clock_state_bind(uint64_t, uint64_t, uint64_t);
bool ffplay_clock_state_sources(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ffplay_clock_state_limit(uint64_t, uint64_t *);
bool ffplay_clock_state_trace(uint64_t, uint64_t);
#endif
