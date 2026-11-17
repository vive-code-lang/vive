/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SIMPLE_IDCT_H
#define VIVE_FFMPEG_SIMPLE_IDCT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_idct_simple(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_idct_compact(uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
#endif
