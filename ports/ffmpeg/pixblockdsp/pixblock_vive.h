/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_PIXBLOCK_H
#define VIVE_FFMPEG_PIXBLOCK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_pixblock_wide(uint64_t depth, uint64_t *wide);
bool vive_pixblock_get(const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t origin, uint64_t pitch, uint64_t wide, uint64_t big);
bool vive_pixblock_diff(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t origin, uint64_t pitch, uint64_t big);
#endif
#endif
