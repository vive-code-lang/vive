/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CRYSTALIZER_H
#define VIVE_FFMPEG_CRYSTALIZER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vcr_history(uint64_t);
bool vcr_output(uint64_t, uint64_t, uint64_t *);
bool vcr_transform(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vcr_release(uint64_t);
bool vcr_send(uint64_t, uint64_t, uint64_t *);
bool vcr_plane(uint64_t, uint64_t);

typedef bool ViveCrystalRow(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t);
ViveCrystalRow vive_crystalizer_f32, vive_crystalizer_f64;
bool vive_crystalizer_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t *);
bool vive_crystalizer_slice(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
