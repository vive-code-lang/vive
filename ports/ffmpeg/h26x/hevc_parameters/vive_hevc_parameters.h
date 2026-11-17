/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HEVC_PARAMETERS_H
#define VIVE_FFMPEG_HEVC_PARAMETERS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hevc_short_term_rps(const uint8_t *src, size_t bytes, uint64_t start, uint64_t cap,
                             const uint8_t *refs, size_t ref_bytes, uint64_t stride, uint64_t count_at,
                             uint64_t count, uint64_t first,
                             uint64_t slice, uint64_t big, uint8_t *fields, size_t field_bytes,
                             uint8_t *deltas, size_t delta_bytes,
                             uint64_t *next, uint64_t *mask, uint64_t *error, uint64_t *detail);
#endif
