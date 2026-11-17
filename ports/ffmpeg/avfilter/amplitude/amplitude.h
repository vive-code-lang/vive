/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AMPLITUDE_H
#define VIVE_FFMPEG_AMPLITUDE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "crusher.h"

bool vive_amplitude_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_contrast_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_dcshift_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_dcshift_threshold(uint64_t, uint64_t, uint64_t *);
bool vamp_sine32(uint64_t, uint64_t *);
bool vamp_sine64(uint64_t, uint64_t *);
bool vamp_allocate(uint64_t, uint64_t, uint64_t *);
bool vamp_plane(uint64_t, uint64_t, uint64_t, uint64_t);
bool vamp_free(uint64_t);
bool vamp_send(uint64_t, uint64_t, uint64_t *);
#endif
