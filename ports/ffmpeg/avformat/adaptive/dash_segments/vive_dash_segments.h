/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DASH_SEGMENTS_H
#define VIVE_DASH_SEGMENTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_dso_clock(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_dso_extent(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_dso_hls(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_dso_number(uint64_t, uint64_t);
bool ff_vive_dso_put(uint64_t, const uint8_t *, size_t);
bool ff_vive_dso_real3(uint64_t, uint64_t);
bool ff_vive_dso_string(uint64_t, uint64_t);
bool vive_dash_segments_output(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_dash_segments_time(uint64_t, uint64_t);
bool vive_dash_segments_window(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
