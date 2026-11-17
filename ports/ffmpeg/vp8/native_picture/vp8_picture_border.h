/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP8_PICTURE_BORDER_H
#define VIVE_VP8_PICTURE_BORDER_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "libavutil/avassert.h"
#include "libavutil/macros.h"

bool vive_vp8_native_border_backup(uint8_t *, size_t, const uint8_t *, size_t,
                                   const uint8_t *, size_t, const uint8_t *, size_t,
                                   uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vp8_native_border_exchange(uint8_t *, size_t, uint8_t *, size_t,
                                     uint8_t *, size_t, uint8_t *, size_t,
                                     uint64_t, uint64_t, uint64_t);

static inline void vive_vp8_backup_border(uint8_t *saved, const uint8_t *y,
                                          const uint8_t *u, const uint8_t *v,
                                          ptrdiff_t stride, ptrdiff_t uv_stride, int simple)
{
    ptrdiff_t y_last = 15 * stride, uv_last = 7 * uv_stride;
    size_t y_origin = -FFMIN(0, y_last), uv_origin = -FFMIN(0, uv_last);
    size_t uv_size = FFMAX(0, uv_last) + uv_origin + 8;
    av_assert0(vive_vp8_native_border_backup(saved, 32,
               y - y_origin, FFMAX(0, y_last) + y_origin + 16,
               u ? u - uv_origin : NULL, u ? uv_size : 0,
               v ? v - uv_origin : NULL, v ? uv_size : 0,
               y_origin, stride, uv_origin, uv_stride, simple));
}

static inline void vive_vp8_exchange_border(uint8_t *saved, uint8_t *y,
                                            uint8_t *u, uint8_t *v,
                                            ptrdiff_t stride, ptrdiff_t uv_stride,
                                            int col, int row, int width, int simple, int swap)
{
    size_t remaining = width - col;
    av_assert0(vive_vp8_native_border_exchange(saved - 32, (remaining + 1) * 32,
               y - stride - 8, 8 + remaining * 16,
               u ? u - uv_stride - 8 : NULL, u ? 16 : 0,
               v ? v - uv_stride - 8 : NULL, v ? 16 : 0,
               row, simple, swap));
}

#endif
