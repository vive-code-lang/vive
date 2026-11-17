/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_ADAPT_H
#define VIVE_VP9_ADAPT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vp9_adapt_coefficients(uint8_t *, size_t, const uint8_t *, size_t,
                                 const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_vp9_adapt_modes(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                          const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                          uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t);
#endif
