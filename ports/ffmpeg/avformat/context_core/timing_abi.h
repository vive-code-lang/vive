/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FORMAT_TIMING_ABI_H
#define VIVE_FORMAT_TIMING_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_format_timing_aspect(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_format_timing_rate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_format_timing_transfer(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t *, uint64_t *);
bool vive_format_timing_codec_timebase(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                      uint64_t *, uint64_t *);
bool vive_format_timing_set_pts(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_format_time_factor(uint64_t, uint64_t);
bool ff_vive_format_time_approximate(uint64_t);
bool ff_vive_format_time_invalid(uint64_t, uint64_t, uint64_t);
bool ff_vive_format_time_install(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
