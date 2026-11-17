/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_RGB_YUV_H
#define VIVE_SWSCALE_RGB_YUV_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_bgr24_slice(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint8_t *, size_t, const uint8_t *, size_t,
                          uint64_t width, uint64_t height, uint64_t s0, uint64_t y0,
                          uint64_t u0, uint64_t v0, uint64_t ss, uint64_t ys,
                          uint64_t cs, uint64_t arithmetic, uint64_t big_endian, uint64_t edge);
#endif
