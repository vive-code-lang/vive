/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_FADE_H
#define VIVE_FFMPEG_FADE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "fade_math.h"
#include "cross_host.h"

bool vfade_llrint(uint64_t, uint64_t *);
bool vfa_new(uint64_t, uint64_t, uint64_t *);
bool vfa_free(uint64_t);
bool vfa_send(uint64_t, uint64_t, uint64_t *);
bool vfa_silence(uint64_t);
bool vfa_render(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_fade_valid_window(uint64_t, uint64_t);
bool vive_fade_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_fade_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_fade_row(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                   uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                   uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
