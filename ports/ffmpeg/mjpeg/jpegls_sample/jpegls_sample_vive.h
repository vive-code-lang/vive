/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_JPEGLS_SAMPLE_H
#define VIVE_JPEGLS_SAMPLE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_jls_bits(uint64_t job, uint64_t width, uint64_t *value);
bool ff_vive_jls_regular(uint64_t job, uint64_t context, uint64_t *bias, uint64_t *error);
bool ff_vive_jls_interrupt(uint64_t job, uint64_t exponent, uint64_t *error);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_jls_sample_layout(uint64_t channels, uint64_t bits, uint64_t width,
                            uint64_t stride, uint64_t *size);
bool vive_jls_sample_line(const uint8_t *previous, size_t previous_size,
                          uint8_t *picture, size_t picture_size, uint64_t job,
                          uint64_t edge, uint64_t near_loss, uint64_t t1, uint64_t t2,
                          uint64_t t3, uint64_t maxval, uint64_t span, uint64_t run_index,
                          uint64_t *next_index);
#endif
#endif
