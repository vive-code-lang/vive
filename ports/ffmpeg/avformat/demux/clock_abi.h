/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DEMUX_CLOCK_ABI_H
#define VIVE_FFMPEG_DEMUX_CLOCK_ABI_H
#include <stdbool.h>
#include <stdint.h>

bool vive_demux_clock_wrap(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_dc_state(uint64_t stream, uint64_t *bits, uint64_t *reference, uint64_t *behavior);
bool ff_vive_dc_set(uint64_t stream, uint64_t reference, uint64_t behavior);
bool ff_vive_dc_stream(uint64_t context, uint64_t index, uint64_t *stream);
bool ff_vive_dc_count(uint64_t context, uint64_t *count);
bool ff_vive_dc_default(uint64_t context, uint64_t *index);
bool ff_vive_dc_next_program(uint64_t context, uint64_t previous, uint64_t index, uint64_t *program);
bool ff_vive_dc_program(uint64_t program, uint64_t *reference, uint64_t *behavior, uint64_t *size);
bool ff_vive_dc_member(uint64_t program, uint64_t index, uint64_t *member);
bool ff_vive_dc_set_program(uint64_t program, uint64_t reference, uint64_t behavior);
bool ff_vive_dc_format(uint64_t context, uint64_t *correct);
bool ff_vive_dc_timebase(uint64_t stream, uint64_t *num, uint64_t *den);
bool ff_vive_dc_history(uint64_t stream, uint64_t *first, uint64_t *start, uint64_t *current);
bool ff_vive_dc_history_set(uint64_t stream, uint64_t first, uint64_t start, uint64_t current);
bool ff_vive_dc_stamps(uint64_t packet, uint64_t *index, uint64_t *dts, uint64_t *pts);
bool ff_vive_dc_stamps_set(uint64_t packet, uint64_t dts, uint64_t pts);
bool ff_vive_dc_force(uint64_t context, uint64_t stream);
bool ff_vive_dc_wallclock(uint64_t context, uint64_t *enabled);
bool ff_vive_dc_now(uint64_t *usec);
#endif
