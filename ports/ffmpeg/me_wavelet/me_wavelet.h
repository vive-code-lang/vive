/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ME_WAVELET_H
#define VIVE_FFMPEG_ME_WAVELET_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_snow_forward_dwt(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_wavelet_score(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                             uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t *);
#endif
#endif
