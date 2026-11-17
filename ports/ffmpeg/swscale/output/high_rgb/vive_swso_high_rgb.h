/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSO_HIGH_RGB_H
#define VIVE_SWSO_HIGH_RGB_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_out_high_packed(uint64_t, uint64_t, uint64_t, uint64_t,
                              const uint8_t *, size_t, const uint8_t *, size_t,
                              const uint8_t *, size_t, uint8_t *, size_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_out_high_planar(uint64_t, uint64_t, uint64_t, uint64_t,
                              const uint8_t *, size_t, const uint8_t *, size_t,
                              const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                              uint8_t *, size_t, uint8_t *, size_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
