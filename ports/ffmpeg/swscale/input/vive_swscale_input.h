/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_INPUT_H
#define VIVE_SWSCALE_INPUT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_input_lane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_input_palette(const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, uint64_t, uint64_t);
bool vive_sws_input_mono(const uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                         uint64_t, uint64_t);
bool vive_sws_input_matrix(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t);
bool vive_sws_input_float_lane(const uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_input_packed_matrix(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                                  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                  uint64_t, uint64_t, uint64_t, uint64_t);
#endif
