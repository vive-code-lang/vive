/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HEVC_PARAMETERS_H
#define VIVE_FFMPEG_HEVC_PARAMETERS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_rps_bit(uint64_t job, uint64_t *value);
bool ff_vive_rps_ue(uint64_t job, uint64_t *value);
bool ff_vive_rps_previous(uint64_t job, uint64_t *count);
bool ff_vive_rps_indexed(uint64_t job, uint64_t slot, uint64_t *count);
bool ff_vive_rps_delta(uint64_t job, uint64_t slot, uint64_t *value);

bool vive_hevc_short_term_rps(uint64_t job, uint64_t count, uint64_t first,
                             uint64_t slice, uint64_t big, uint8_t *fields, size_t field_bytes,
                             uint8_t *deltas, size_t delta_bytes,
                             uint64_t *mask, uint64_t *error, uint64_t *detail);
#endif
