/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FLOAT_DSP_H
#define VIVE_FLOAT_DSP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Prefix, suffix and byte offset into the writable destination. */
#define VIVE_DSP_SOURCE const uint8_t *, size_t, const uint8_t *, size_t, uint64_t
typedef bool ViveDSPMap(uint8_t *, size_t, VIVE_DSP_SOURCE, VIVE_DSP_SOURCE,
                        VIVE_DSP_SOURCE, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
ViveDSPMap vive_fdsp_map_f32, vive_fdsp_map_f64;
bool vive_fdsp_pairs(uint8_t *, size_t, VIVE_DSP_SOURCE, VIVE_DSP_SOURCE,
                      VIVE_DSP_SOURCE, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#undef VIVE_DSP_SOURCE
bool vive_fdsp_butterflies(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_fdsp_select(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                      uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_dsp_rvv_chunk(uint64_t, uint64_t *);
bool vive_dsp_dot_bits(const uint8_t *, size_t, const uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

#endif
