/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_FREQUENCY_SHIFT_H
#define VIVE_FFMPEG_FREQUENCY_SHIFT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef bool ShiftPlane(const uint8_t *source, size_t source_size,
                       const uint8_t *taps, size_t tap_size, uint8_t *out, size_t out_size,
                       uint8_t *history, size_t history_size, uint64_t order, uint64_t frequency,
                       uint64_t rate, uint64_t position, uint64_t shift, uint64_t level, uint64_t big);
extern ShiftPlane vive_shift_f32, vive_shift_f64;
bool vive_shift_coefficients(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_shift_prepare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_shift_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_shift_process(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_shift_slice(uint64_t, uint64_t, uint64_t, uint64_t);

bool vfs_taps(uint64_t, uint64_t, uint64_t);
bool vfs_history(uint64_t);
bool vfs_execute(uint64_t);
bool vfs_plane(uint64_t, uint64_t);
bool vfs_output(uint64_t, uint64_t, uint64_t *);
bool vfs_render(uint64_t, uint64_t, uint64_t);
bool vfs_free(uint64_t);
bool vfs_send(uint64_t, uint64_t, uint64_t *);
#endif
