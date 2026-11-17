/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_JLS_ENTROPY_H
#define VIVE_JLS_ENTROPY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_jls_peek32(uint64_t reader, uint64_t *value);
bool ff_vive_jls_cached_bit(uint64_t reader, uint64_t *value, uint64_t *position);
bool ff_vive_jls_cached_read(uint64_t reader, uint64_t width, uint64_t *value, uint64_t *position);
bool ff_vive_jls_cached_skip(uint64_t reader, uint64_t width, uint64_t *position);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_jls_entropy_code(const uint8_t *bytes, size_t length, uint64_t position,
                           uint64_t bit_size, uint64_t cursor_limit, uint64_t k, uint64_t limit,
                           uint64_t escape, uint64_t reader, uint64_t *next, uint64_t *code);
bool vive_jls_regular_adapt(uint64_t a, uint64_t b, uint64_t c, uint64_t n,
                            uint64_t reset, uint64_t step, uint64_t error, uint64_t *sum,
                            uint64_t *bias, uint64_t *correction, uint64_t *count, uint64_t *delta);
bool vive_jls_interrupt_adapt(uint64_t a, uint64_t b, uint64_t n, uint64_t reset, uint64_t step,
                              uint64_t run_type, uint64_t k, uint64_t code, uint64_t *sum,
                              uint64_t *bias, uint64_t *count, uint64_t *delta);
#endif
#endif
