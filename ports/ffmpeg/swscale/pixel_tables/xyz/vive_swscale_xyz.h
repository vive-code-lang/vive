/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_XYZ_H
#define VIVE_SWSCALE_XYZ_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_xyz_transform(const uint8_t *prefix, size_t before, const uint8_t *suffix, size_t after,
                            uint8_t *dst, size_t capacity, const uint8_t *decode, size_t nin,
                            const uint8_t *encode, size_t nout, const uint8_t *matrix, size_t nmat,
                            uint8_t *pending, size_t ntemp, uint64_t middle, uint64_t shared,
                            uint64_t s0, uint64_t d0, uint64_t ss, uint64_t ds, uint64_t width,
                            uint64_t height, uint64_t big, uint64_t native_big, uint64_t grouped);
#endif
