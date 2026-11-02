/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_JPEGLS_CONTEXT_H
#define VIVE_JPEGLS_CONTEXT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_jls_downscale(uint8_t *sums, size_t sums_size, uint8_t *biases, size_t bias_size,
                        uint8_t *counts, size_t count_size, uint64_t q, uint64_t reset,
                        uint64_t big);
bool vive_jls_regular(uint8_t *sums, size_t sums_size, uint8_t *biases, size_t bias_size,
                      uint8_t *corrections, size_t correction_size, uint8_t *counts, size_t count_size,
                      uint64_t q, uint64_t reset, uint64_t twonear, uint64_t error, uint64_t big,
                      uint64_t *scaled);
#endif
#endif
