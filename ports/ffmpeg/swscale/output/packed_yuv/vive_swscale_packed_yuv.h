/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_PACKED_YUV_H
#define VIVE_SWSCALE_PACKED_YUV_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_sws_output_sample(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_yuv_pair(uint64_t, uint64_t, uint64_t,
                       const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_yuv_full(uint64_t, uint64_t, uint64_t, uint64_t,
                       const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_yuv_gray_alpha(uint64_t, uint64_t, const uint8_t *, size_t, uint8_t *, size_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_yuv_packed_mono(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                       uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
