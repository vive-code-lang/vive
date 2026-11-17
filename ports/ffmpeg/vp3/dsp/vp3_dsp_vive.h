/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP3_DSP_H
#define VIVE_VP3_DSP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vp3_idct(uint8_t *, size_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_vp3_filter(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t);
bool vive_vp3_bounds(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vp3_average(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                      uint64_t, uint64_t, uint64_t);
#endif
#endif
