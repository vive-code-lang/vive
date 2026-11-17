/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_VOLUME_H
#define VIVE_FFMPEG_VOLUME_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_volume_s16le(uint8_t *plane, size_t bytes, uint64_t gain_q8, uint64_t *written);
bool vive_volume_plane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_volume_frame(uint64_t, uint64_t, uint64_t *);
bool vvol_geometry(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvol_new_output(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vvol_scale(uint64_t, uint64_t, uint64_t, uint64_t);
bool vvol_dispose(uint64_t);
bool vvol_clock(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vvol_send(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
