/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DENORM_H
#define VIVE_FFMPEG_DENORM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_denorm_row(const uint8_t *source, size_t source_size, uint8_t *dest, size_t dest_size,
                     uint64_t width, uint64_t level, uint64_t phase, uint64_t mode, uint64_t big);
bool vive_denorm_slice(uint64_t row, uint64_t channels, uint64_t job, uint64_t jobs);
bool vive_denorm_frame(uint64_t link, uint64_t input, uint64_t writable, uint64_t channels,
                       uint64_t threads, uint64_t phase, uint64_t samples, uint64_t db,
                       uint64_t oom, uint64_t *code);

bool vden_exp(uint64_t, uint64_t *);
bool vden_allocate(uint64_t, uint64_t, uint64_t *);
bool vden_copy_props(uint64_t, uint64_t);
bool vden_execute(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vden_advance(uint64_t, uint64_t);
bool vden_release(uint64_t);
bool vden_submit(uint64_t, uint64_t, uint64_t *);
bool vden_channel(uint64_t, uint64_t);
#endif
