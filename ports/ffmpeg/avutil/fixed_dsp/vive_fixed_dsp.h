/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_FIXED_DSP_H
#define VIVE_FFMPEG_FIXED_DSP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
#define VIVE_FIXED_INPUT const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t
bool vive_av_fixed_product(uint8_t *, size_t, VIVE_FIXED_INPUT, VIVE_FIXED_INPUT,
                           VIVE_FIXED_INPUT, uint64_t, uint64_t);
bool vive_av_fixed_window(uint8_t *, size_t, VIVE_FIXED_INPUT, VIVE_FIXED_INPUT,
                          VIVE_FIXED_INPUT, uint64_t, uint64_t, uint64_t, uint64_t);
#undef VIVE_FIXED_INPUT
bool vive_av_fixed_dot(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_av_fixed_butterflies(uint8_t *, size_t, uint8_t *, size_t, uint64_t);
#endif
#endif
