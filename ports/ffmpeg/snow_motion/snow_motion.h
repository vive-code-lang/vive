/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SNOW_MOTION_H
#define VIVE_SNOW_MOTION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "picture_api.h"

bool ff_vive_snow_reference(uint64_t job, uint64_t x, uint64_t y, uint64_t width, uint64_t height,
                            uint64_t plane_w, uint64_t plane_h, uint64_t edge);
bool ff_vive_snow_fraction(uint64_t job, uint64_t dx, uint64_t dy);
bool ff_vive_snow_tile(uint64_t job, uint64_t table, uint64_t phase, uint64_t x, uint64_t y);
bool ff_vive_snow_overlap_line(uint64_t job, uint64_t y);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_snow_fractional(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t source, uint64_t target, uint64_t pitch, uint64_t w, uint64_t h,
                          uint64_t dx, uint64_t dy, uint64_t fast, uint64_t diagonal,
                          uint64_t c0, uint64_t c1, uint64_t c2, uint64_t c3);
bool vive_snow_predict(uint64_t job, uint8_t *, size_t, uint64_t target, uint64_t pitch,
                       uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t intra,
                       uint64_t color, uint64_t plane, uint64_t chroma_shift, uint64_t scale,
                       uint64_t mx, uint64_t my, uint64_t pw, uint64_t ph, uint64_t fast);
bool vive_snow_overlap(uint64_t job, uint64_t height);
bool vive_snow_blend_row(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                         uint8_t *, size_t, uint64_t width, uint64_t weight_stride,
                         uint64_t add, uint64_t big);
#endif
#endif
