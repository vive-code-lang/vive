/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_MPEG12_ENCODER_H
#define VIVE_FFMPEG_MPEG12_ENCODER_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
#define VIVE_MPV_SOURCE const uint8_t *, size_t
bool vive_mpeg12_encode_coeffs(uint8_t *, size_t, VIVE_MPV_SOURCE, VIVE_MPV_SOURCE, VIVE_MPV_SOURCE,
                               VIVE_MPV_SOURCE, VIVE_MPV_SOURCE, VIVE_MPV_SOURCE, VIVE_MPV_SOURCE,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mpeg12_motion_code(VIVE_MPV_SOURCE, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mpeg12_ac_costs(uint8_t *, size_t, VIVE_MPV_SOURCE, VIVE_MPV_SOURCE, VIVE_MPV_SOURCE, uint64_t);
bool vive_mpeg12_search_costs(uint8_t *, size_t, uint8_t *, size_t, VIVE_MPV_SOURCE, uint64_t, uint64_t, uint64_t);
#undef VIVE_MPV_SOURCE
#endif
#endif
