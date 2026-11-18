/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_RAW_TILE_API_H
#define VIVE_PRORES_RAW_TILE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_prores_raw_coefficients(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *,
                                  size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_prores_raw_decode_tile(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t *);
bool ff_vive_raw_put(uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t,
                     const uint8_t *, size_t);
#endif
