/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_YUVPACK_H
#define VIVE_SWSCALE_YUVPACK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_422_pairs(uint64_t width, uint64_t group, uint64_t *pairs);
bool vive_sws_pack_422(const uint8_t *, size_t, const uint8_t *, size_t,
                       const uint8_t *, size_t, const uint8_t *, size_t,
                       const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t ym, uint64_t yn, uint64_t um, uint64_t un, uint64_t vm, uint64_t vn,
                       uint64_t width, uint64_t height, uint64_t y0, uint64_t u0, uint64_t v0, uint64_t d0,
                       uint64_t ys, uint64_t cs, uint64_t vs, uint64_t ds, uint64_t rows_per_chroma,
                       uint64_t uyvy, uint64_t group, uint64_t big_endian, uint64_t full, uint64_t alignment);
#endif
