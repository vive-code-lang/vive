/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_YUV_UNPACK_H
#define VIVE_SWSCALE_YUV_UNPACK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_sws_unpack_layout(uint64_t w, uint64_t h, uint64_t ss, uint64_t ys, uint64_t cs,
                            uint64_t half, uint64_t mode, uint64_t *pixels, uint64_t *pairs,
                            uint64_t *bounded);
bool vive_sws_unpack_yuv(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t w, uint64_t h, uint64_t pixels, uint64_t pairs, uint64_t s0,
                         uint64_t y0, uint64_t u0, uint64_t v0, uint64_t ss, uint64_t ys, uint64_t cs, uint64_t vs,
                         uint64_t luma_byte, uint64_t half, uint64_t mode);
bool ff_vive_sws_unpack_source_byte(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_unpack_publish_byte(uint64_t, uint64_t, uint64_t);
bool vive_sws_unpack_rvv_strip(uint64_t *);
bool vive_swu_ordered(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                      uint64_t state, uint64_t w, uint64_t h, uint64_t pixels, uint64_t pairs,
                      uint64_t ss, uint64_t ys, uint64_t cs, uint64_t vs,
                      uint64_t ybyte, uint64_t half, uint64_t mode, uint64_t lanes, uint64_t big);
#endif
