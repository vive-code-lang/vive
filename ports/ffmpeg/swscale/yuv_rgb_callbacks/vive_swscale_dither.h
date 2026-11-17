/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_DITHER_H
#define VIVE_SWSCALE_DITHER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_yuv_dither(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t depth, uint64_t sub, uint64_t width, uint64_t height, uint64_t slice_y,
                         uint64_t y0, uint64_t u0, uint64_t v0, uint64_t d0,
                         uint64_t ys, uint64_t us, uint64_t vs, uint64_t ds);
bool vive_sws_yuv_mono(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t width, uint64_t height, uint64_t slice_y, uint64_t y0, uint64_t d0,
                       uint64_t ys, uint64_t ds, uint64_t neutral);
bool vive_sws_yuv_dither16(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           uint8_t *, size_t, uint64_t depth, uint64_t sub, uint64_t width, uint64_t height, uint64_t phase,
                           uint64_t y0, uint64_t u0, uint64_t v0, uint64_t d0,
                           uint64_t ys, uint64_t us, uint64_t vs, uint64_t ds, uint64_t cy,
                           uint64_t rv, uint64_t bu, uint64_t gu, uint64_t gv, uint64_t bias);
#endif
