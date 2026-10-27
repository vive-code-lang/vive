/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP8_DSP_H
#define VIVE_VP8_DSP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vp8_motion(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vp8_filter_edge(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vp8_residual_add(uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vp8_scatter_dc(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
#endif
