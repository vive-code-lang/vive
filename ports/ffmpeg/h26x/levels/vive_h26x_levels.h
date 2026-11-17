/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_H26X_LEVELS_H
#define VIVE_FFMPEG_H26X_LEVELS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_h264_level(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_h265_profile(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_h265_level(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t *);
bool ff_vive_level_avc_row(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_level_profile_id(uint64_t, uint64_t *);
bool ff_vive_level_profile_flag(uint64_t, uint64_t, uint64_t *);
bool ff_vive_level_profile_limits(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_level_hevc_row(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
