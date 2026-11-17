/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWR_DITHER_H
#define VIVE_SWR_DITHER_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_swr_dither_noise(uint8_t *scratch, size_t scratch_size, uint8_t *output, size_t output_size,
                           uint64_t count, uint64_t seed, uint64_t method, uint64_t scale,
                           uint64_t format, uint64_t big_endian);
bool vive_swr_dither_plan(uint8_t *coefficients, size_t coefficients_size, uint8_t *errors, size_t errors_size,
                          uint64_t input, uint64_t output, uint64_t output_bits, uint64_t rate,
                          uint64_t method, uint64_t gain, uint64_t old_taps, uint64_t width, uint64_t big_endian,
                          uint64_t *status, uint64_t *selected, uint64_t *taps, uint64_t *scale, uint64_t *inverse);
bool vive_swr_dither_shape(const uint8_t *source, size_t source_size, const uint8_t *noise, size_t noise_size,
                           const uint8_t *coefficients, size_t coefficients_size, uint8_t *output, size_t output_size,
                           uint8_t *errors, size_t errors_size, uint64_t count, uint64_t format, uint64_t taps,
                           uint64_t position, uint64_t scale, uint64_t inverse, uint64_t big_endian,
                           uint64_t *next_position);
#endif
