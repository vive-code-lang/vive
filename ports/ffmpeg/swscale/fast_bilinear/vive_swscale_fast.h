/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_FAST_H
#define VIVE_SWSCALE_FAST_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_fast_bilinear(const uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_fast_segments(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_fast_vsx(const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t);
#endif
