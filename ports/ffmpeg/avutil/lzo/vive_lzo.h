/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LZO_H
#define VIVE_LZO_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_lzo_decode(const uint8_t *prefix, size_t before, const uint8_t *suffix, size_t after,
                     uint8_t *dst, size_t capacity, uint64_t middle, uint64_t shared,
                     uint64_t input, uint64_t output, uint64_t *inleft, uint64_t *outleft, uint64_t *status);
#endif
