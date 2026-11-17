/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_NV_RGB_H
#define VIVE_SWSCALE_NV_RGB_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_nv_rgb(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                     uint64_t width, uint64_t height, uint64_t y0, uint64_t c0, uint64_t d0,
                     uint64_t ys, uint64_t cs, uint64_t ds, uint64_t vu, uint64_t bpp,
                     uint64_t rshift, uint64_t gshift, uint64_t bshift, uint64_t opaque,
                     uint64_t cy, uint64_t rv, uint64_t bu, uint64_t gu, uint64_t gv, uint64_t offset);
#endif
