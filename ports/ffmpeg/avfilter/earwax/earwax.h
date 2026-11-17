/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_EARWAX_H
#define VIVE_FFMPEG_EARWAX_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vew_allocate(uint64_t, uint64_t, uint64_t *);
bool vew_filter(uint64_t, uint64_t, uint64_t);
bool vew_dispose(uint64_t);
bool vew_send(uint64_t, uint64_t, uint64_t *);
bool vive_earwax_frame(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_earwax_samples(const uint8_t *, size_t, const uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t *);
#endif
