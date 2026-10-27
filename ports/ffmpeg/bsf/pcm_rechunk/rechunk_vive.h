/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PCM_RECHUNK_H
#define VIVE_PCM_RECHUNK_H
#include <stdbool.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rechunk_setup(uint64_t channels, uint64_t rate, uint64_t bits, uint64_t fixed,
                        uint64_t num, uint64_t den, uint64_t *width);
bool vive_rechunk_clock(uint64_t n, uint64_t rate, uint64_t fixed,
                        uint64_t num, uint64_t den, uint64_t *samples);
bool vive_rechunk_advance(uint64_t pts, uint64_t dts, uint64_t count,
                          uint64_t *next_pts, uint64_t *next_dts);
bool vive_rechunk_filter(uint64_t job, uint64_t samples, uint64_t width, uint64_t pad,
                         uint64_t silence_class, uint64_t eof, uint64_t *status);

#endif

bool ff_vive_rechunk_sizes(uint64_t job, uint64_t *input, uint64_t *staged);
bool ff_vive_rechunk_allocate(uint64_t job, uint64_t size, uint64_t *handle, uint64_t *status);
bool ff_vive_rechunk_properties(uint64_t job, uint64_t handle, uint64_t *status);
bool ff_vive_rechunk_empty(uint64_t handle);
bool ff_vive_rechunk_unref(uint64_t handle);
bool ff_vive_rechunk_append(uint64_t job, uint64_t count);
bool ff_vive_rechunk_drain(uint64_t job, uint64_t count, uint64_t samples);
bool ff_vive_rechunk_unref_input(uint64_t job);
bool ff_vive_rechunk_fetch(uint64_t job, uint64_t *status);
bool ff_vive_rechunk_rescale(uint64_t job);
bool ff_vive_rechunk_ref(uint64_t job, uint64_t count, uint64_t *status);
bool ff_vive_rechunk_move_input(uint64_t job);
bool ff_vive_rechunk_move_staged(uint64_t job);
bool ff_vive_rechunk_pad(uint64_t job, uint64_t target, uint64_t value);
bool ff_vive_rechunk_deliver(uint64_t job, uint64_t samples);
#endif
