/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DASH_TIMELINE_H
#define VIVE_DASH_TIMELINE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_dash_mode(uint64_t, uint64_t, uint64_t);
bool ff_vive_dash_now(uint64_t, uint64_t *);
bool ff_vive_dash_rescale(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dash_row(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_dash_timeline_current(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dash_timeline_maximum(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dash_timeline_minimum(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dash_timeline_next(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dash_timeline_parse_field(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_dash_timeline_start(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
