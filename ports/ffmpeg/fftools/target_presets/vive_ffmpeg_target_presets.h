/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_TARGET_PRESETS_H
#define VIVE_FFMPEG_TARGET_PRESETS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool fftg_assign(uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t);
bool fftg_error(uint64_t, uint64_t, uint64_t);
bool fftg_finish(uint64_t);
bool fftg_inputs(uint64_t *);
bool fftg_norm(uint64_t);
bool fftg_preload(uint64_t);
bool fftg_rate(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool fftg_streams(uint64_t, uint64_t *);
bool vive_ffmpeg_target(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t *result);
#endif
