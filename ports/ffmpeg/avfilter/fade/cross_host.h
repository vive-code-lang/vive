/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CROSSFADE_H
#define VIVE_FFMPEG_CROSSFADE_H

#include <stdbool.h>
#include <stdint.h>

bool xf_add_pad(uint64_t, uint64_t, uint64_t *);
bool xf_output_status(uint64_t, uint64_t *);
bool xf_stop_input(uint64_t, uint64_t, uint64_t);
bool xf_frames(uint64_t, uint64_t, uint64_t *);
bool xf_queued(uint64_t, uint64_t, uint64_t *);
bool xf_head_size(uint64_t, uint64_t, uint64_t *);
bool xf_eof(uint64_t, uint64_t, uint64_t *);
bool xf_acknowledge(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool xf_end_output(uint64_t, uint64_t, uint64_t);
bool xf_wanted(uint64_t);
bool xf_request(uint64_t, uint64_t);
bool xf_advance(uint64_t, uint64_t);
bool xf_short(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool xf_allocate(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool xf_dequeue(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool xf_clock_fields(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool xf_stamp(uint64_t, uint64_t, uint64_t, uint64_t);
bool xf_render(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool vive_fade_cross_init(uint64_t, uint64_t, uint64_t *);
bool vive_fade_cross_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
