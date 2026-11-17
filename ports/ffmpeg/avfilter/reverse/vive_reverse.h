/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_REVERSE_H
#define VIVE_FFMPEG_REVERSE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_reverse_init(uint64_t ctx, uint64_t initial, uint64_t oom, uint64_t *code);
bool vive_reverse_push(uint64_t ctx, uint8_t *state, size_t size, uint64_t input,
                       uint64_t oom, uint64_t *code);
bool vive_reverse_request(uint64_t ctx, uint8_t *state, size_t size, uint64_t audio,
                          uint64_t eof, uint64_t *code);
bool vive_reverse_uninit(uint64_t ctx, uint8_t *state, size_t size);
bool vive_reverse_samples(uint8_t *plane, size_t len, uint64_t stride);

bool vrev_reserve(uint64_t, uint64_t);
bool vrev_capacity(uint64_t, uint64_t *);
bool vrev_stash(uint64_t, uint64_t, uint64_t);
bool vrev_take(uint64_t, uint64_t, uint64_t *);
bool vrev_free_slot(uint64_t, uint64_t);
bool vrev_free_table(uint64_t);
bool vrev_release(uint64_t);
bool vrev_submit(uint64_t, uint64_t, uint64_t *);
bool vrev_pull(uint64_t, uint64_t *);
bool vrev_time(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vrev_stamp(uint64_t, uint64_t, uint64_t);
bool vrev_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vrev_reverse_plane(uint64_t, uint64_t, uint64_t);
#endif
