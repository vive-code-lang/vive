/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_EVENTS_H
#define VIVE_FFPLAY_EVENTS_H
#include <stdbool.h>
#include <stdint.h>
bool vive_play_event_run(uint64_t,uint64_t);
bool vive_play_event_recent(uint64_t,uint64_t,uint64_t,uint64_t*);
bool vive_play_event_seek(uint64_t,uint64_t,uint64_t,uint64_t);
bool vive_play_event_pause_clock(uint64_t);
bool vive_play_event_step(uint64_t);
bool vive_play_event_display(uint64_t);
bool vive_play_event_dimension(uint64_t,uint64_t,uint64_t,uint64_t*);
#endif
