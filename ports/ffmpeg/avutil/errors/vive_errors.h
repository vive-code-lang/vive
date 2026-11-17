/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ERRORS_H
#define VIVE_FFMPEG_ERRORS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_averror_fallback(uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_averror_render(uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_error_system(uint64_t, uint8_t *, size_t, uint64_t *);
#endif
