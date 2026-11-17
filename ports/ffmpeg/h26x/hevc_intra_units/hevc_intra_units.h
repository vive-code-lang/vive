/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_INTRA_UNITS_H
#define VIVE_HEVC_INTRA_UNITS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hevc_pu_modes(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
    uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
    uint64_t low, uint64_t range, uint64_t end, uint64_t unchecked, uint64_t x, uint64_t y,
    uint64_t log_cb, uint64_t log_ctb, uint64_t log_pu, uint64_t pitch, uint64_t mv_size,
    uint64_t flag_offset, uint64_t ctb_left, uint64_t split, uint64_t format, uint64_t mpm,
    uint64_t rem, uint64_t *new_low, uint64_t *new_range, uint64_t *used,
    uint64_t *new_mpm, uint64_t *new_rem);
bool vive_hevc_pu_default(uint8_t *, size_t, uint8_t *, size_t, uint64_t x, uint64_t y,
    uint64_t log_cb, uint64_t log_pu, uint64_t pitch, uint64_t mv_size, uint64_t flag_offset,
    uint64_t intra);
#endif
#endif
