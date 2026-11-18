/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ADAPTIVE_H
#define VIVE_FFMPEG_ADAPTIVE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "adaptive_samples.h"

bool vive_adaptive_formats(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_adaptive_init(uint64_t, uint64_t, uint64_t *);
bool vive_adaptive_config(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_adaptive_close(uint64_t);
bool vive_adaptive_slice(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_adaptive_activate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_adaptive_dot_profile(uint64_t, uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t *);
bool vad_probe_dot(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                   uint64_t, uint64_t, uint64_t *);

bool vad_allocate_dsp(uint64_t);
bool vad_release_dsp(uint64_t);
bool vad_set_kernel(uint64_t, uint64_t);
bool vad_ensure_buffer(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vad_configure_math(uint64_t);
bool vad_release_buffer(uint64_t, uint64_t);
#endif
