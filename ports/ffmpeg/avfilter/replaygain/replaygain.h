/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_REPLAYGAIN_H
#define VIVE_FFMPEG_REPLAYGAIN_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_replaygain_formats(uint64_t job, uint64_t *code);
bool vive_replaygain_config(uint64_t ctx, uint8_t *state, size_t state_size, uint64_t rate,
                            uint64_t invalid, uint64_t *code);
bool vive_replaygain_frame(uint64_t ctx, uint64_t input, uint64_t count, uint64_t oom, uint64_t *code);
bool vive_replaygain_request(uint64_t ctx, const uint8_t *histogram, size_t histogram_size, uint64_t eof,
                             uint64_t *code);
bool vive_replaygain_analyze(const uint8_t *source, size_t source_size, uint8_t *scratch,
                             size_t scratch_size, uint8_t *histories, size_t histories_size,
                             uint8_t *state, size_t state_size, uint8_t *histogram, size_t histogram_size,
                             uint64_t old_peak, uint64_t big, uint64_t *peak);

bool vrg_allocate(uint64_t, uint64_t, uint64_t *);
bool vrg_finish_rates(uint64_t, uint64_t *);
bool vrg_formats(uint64_t, uint64_t, uint64_t *);
bool vrg_observe(uint64_t, uint64_t, uint64_t);
bool vrg_publish(uint64_t, uint64_t);
bool vrg_rate(uint64_t, uint64_t, uint64_t *);
bool vrg_release(uint64_t);
bool vrg_request(uint64_t, uint64_t *);
bool vrg_size(uint64_t, uint64_t);
bool vrg_submit(uint64_t, uint64_t, uint64_t *);
#endif
