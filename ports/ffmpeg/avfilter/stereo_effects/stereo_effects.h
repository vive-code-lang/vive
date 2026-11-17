/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_STEREO_EFFECTS_H
#define VIVE_FFMPEG_STEREO_EFFECTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vse_alloc(uint64_t, uint64_t, uint64_t *);
bool vse_render(uint64_t, uint64_t, uint64_t);
bool vse_drop(uint64_t);
bool vse_send(uint64_t, uint64_t, uint64_t *);

bool vive_stereo_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_extrastereo(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_stereo_delay_size(uint64_t, uint64_t, uint64_t *);
bool vive_stereowiden(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_haas_capacity(uint64_t, uint64_t *);
bool vive_haas_delay(uint64_t, uint64_t, uint64_t *);
bool vive_haas_balance(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_stereo_haas(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
