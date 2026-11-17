/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_BIQUAD_CONFIG_IO_H
#define VIVE_FFMPEG_BIQUAD_CONFIG_IO_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vbi_set_bypass(uint64_t, uint64_t);
bool vbi_warn_frequency(uint64_t);
bool vbi_trace_taps(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vbi_set_format(uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_biquad_configure(const uint8_t *input_a, size_t input_a_len, const uint8_t *input_b, size_t input_b_len,
                           uint8_t *a, size_t a_len, uint8_t *b, size_t b_len,
                           uint8_t *a32, size_t a32_len, uint8_t *b32, size_t b32_len,
                           uint64_t link, uint64_t reset, uint64_t kind, uint64_t width_kind, uint64_t poles,
                           uint64_t csg, uint64_t mode, uint64_t normalize, uint64_t order, uint64_t block,
                           uint64_t rate_bits, uint64_t frequency, uint64_t width, uint64_t gain_db,
                           uint64_t big, uint64_t invalid, uint64_t no_mem, uint64_t *why);
#endif
#endif
