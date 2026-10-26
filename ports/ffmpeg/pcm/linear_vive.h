/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_LINEAR_EXPORTS_H
#define VIVE_FFMPEG_LINEAR_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef bool PCMMap(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
PCMMap vive_pcm_u8;
#define VIVE_PCM_ORDERS(kind) \
    vive_pcm_##kind##_ll, vive_pcm_##kind##_lb, vive_pcm_##kind##_bl, vive_pcm_##kind##_bb
PCMMap VIVE_PCM_ORDERS(16);
PCMMap VIVE_PCM_ORDERS(32);
PCMMap VIVE_PCM_ORDERS(64);
PCMMap VIVE_PCM_ORDERS(unpack24);
PCMMap VIVE_PCM_ORDERS(pack24);

#endif
