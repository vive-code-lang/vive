/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_IMGUTILS_COLOR_API_H
#define VIVE_IMGUTILS_COLOR_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_img_color_rows(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_img_color_fill(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint8_t *,
                         size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_img_color_live_row(uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *,
                                size_t, uint64_t *);
bool ff_vive_img_color_plane(uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t);
#endif
