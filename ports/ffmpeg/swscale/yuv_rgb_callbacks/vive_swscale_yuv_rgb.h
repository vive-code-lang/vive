/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_YUV_RGB_H
#define VIVE_SWSCALE_YUV_RGB_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_yuv_slice_layout(uint64_t kind, uint64_t width, uint64_t height,
                               uint64_t stride, uint64_t bpp, uint64_t sub,
                               uint64_t *pixels, uint64_t *luma_rows, uint64_t *chroma_rows);
bool vive_sws_prepare_yuv_lookup(const uint8_t *, size_t, const uint8_t *, size_t,
                                 const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                                 uint64_t table_base, uint64_t wide_pointer, uint64_t big_endian);
bool vive_sws_yuv_lookup(const uint8_t *, size_t, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *, size_t,
                         const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t layout, uint64_t sub, uint64_t width, uint64_t height,
                         uint64_t y0, uint64_t u0, uint64_t v0, uint64_t d0,
                         uint64_t ys, uint64_t us, uint64_t vs, uint64_t ds);
bool vive_sws_direct_rgb(const uint8_t *, size_t, const uint8_t *, size_t,
                         const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t layout, uint64_t kind, uint64_t sub, uint64_t width, uint64_t height,
                         uint64_t y0, uint64_t u0, uint64_t v0, uint64_t d0,
                         uint64_t ys, uint64_t us, uint64_t vs, uint64_t ds, uint64_t cy, uint64_t rv,
                         uint64_t bu, uint64_t gu, uint64_t gv, uint64_t bias, uint64_t bpp);
bool vive_sws_yuv_alpha(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                        const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                        uint8_t *, size_t, uint64_t layout, uint64_t leading, uint64_t kind,
                        uint64_t sub, uint64_t width, uint64_t height,
                        uint64_t y0, uint64_t u0, uint64_t v0, uint64_t a0, uint64_t d0,
                        uint64_t ys, uint64_t us, uint64_t vs, uint64_t as, uint64_t ds,
                        uint64_t cy, uint64_t rv, uint64_t bu, uint64_t gu, uint64_t gv, uint64_t bias);
bool vive_sws_yuv_mixed(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                        const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t layout, uint64_t leading, uint64_t kind, uint64_t width, uint64_t height,
                        uint64_t y0, uint64_t u0, uint64_t v0, uint64_t d0,
                        uint64_t ys, uint64_t us, uint64_t vs, uint64_t ds,
                        uint64_t cy, uint64_t rv, uint64_t bu, uint64_t gu, uint64_t gv, uint64_t bias, uint64_t bpp);
#endif
