/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_RGB_YUV_H
#define VIVE_SWSCALE_RGB_YUV_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_bgr_convert(uint64_t job, uint64_t row, uint64_t uoff, uint64_t voff,
                         uint64_t x, uint64_t w, uint64_t h, uint64_t mode);
bool vive_sws_bgr_dispatch(uint64_t job, uint64_t w, uint64_t h, uint64_t us, uint64_t vs,
                           uint64_t base, uint64_t extent, uint64_t separate, uint64_t mode);
bool ff_vive_swbgr_read(uint64_t state, uint64_t at, uint64_t *value);
bool ff_vive_swbgr_put(uint64_t state, uint64_t at, uint64_t value);

bool vive_sws_bgr24_slice(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint8_t *, size_t, const uint8_t *, size_t,
                          uint64_t width, uint64_t height, uint64_t s0, uint64_t y0,
                          uint64_t u0, uint64_t v0, uint64_t ss, uint64_t ys,
                          uint64_t cs, uint64_t arithmetic, uint64_t big_endian, uint64_t edge);
bool vive_swbgr_stage(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                      uint64_t state, uint64_t w, uint64_t h, uint64_t s0, uint64_t y0,
                      uint64_t u0, uint64_t v0, uint64_t ss, uint64_t ys, uint64_t cs,
                      uint64_t vs, uint64_t big, uint64_t mode, uint64_t edge,
                      uint64_t source_low, uint64_t source_high, uint64_t y_low, uint64_t y_high);
bool vive_swbgr_mmx_shape(uint64_t width, uint64_t height, uint64_t *rows, uint64_t *source,
                          uint64_t *luma, uint64_t *chroma, uint64_t *coefficients);
bool vive_sws_bgr_mmx(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t state,
                      uint64_t w, uint64_t h, uint64_t s0, uint64_t y0, uint64_t u0, uint64_t v0,
                      uint64_t ss, uint64_t ys, uint64_t cs, uint64_t vs, uint64_t big, uint64_t matrix0,
                      const uint8_t *bounds, size_t bounds_size);
#endif
