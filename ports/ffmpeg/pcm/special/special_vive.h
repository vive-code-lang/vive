/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_SPECIAL_PCM_EXPORTS_H
#define VIVE_FFMPEG_SPECIAL_PCM_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef bool ViveSpecialMap(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
typedef bool ViveScaleMap(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
#define VIVE_PCM_PAIR(name) vive_##name##_l, vive_##name##_b
ViveSpecialMap VIVE_PCM_PAIR(daud_encode), VIVE_PCM_PAIR(daud_decode), vive_sga_decode_u8;
ViveSpecialMap VIVE_PCM_PAIR(vidc_encode), VIVE_PCM_PAIR(vidc_decode), VIVE_PCM_PAIR(lxf_decode);
ViveScaleMap VIVE_PCM_PAIR(scale_float);
#undef VIVE_PCM_PAIR
#endif
