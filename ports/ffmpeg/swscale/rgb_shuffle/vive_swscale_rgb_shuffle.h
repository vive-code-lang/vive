/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_RGB_SHUFFLE_H
#define VIVE_SWSCALE_RGB_SHUFFLE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_rgb_packed(const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_rgb_wide(const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_rgb_shuffle(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
#endif
