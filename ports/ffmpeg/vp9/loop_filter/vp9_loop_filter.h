/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_LOOP_FILTER_H
#define VIVE_VP9_LOOP_FILTER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_vp9_filter_plane(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_filter_edge(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vp9_filter_pixels(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
