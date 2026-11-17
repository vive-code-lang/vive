/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_RGB_PLANES_H
#define VIVE_SWSCALE_RGB_PLANES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_interleave_bytes(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t w, uint64_t h, uint64_t a0, uint64_t b0, uint64_t d0,
                               uint64_t as, uint64_t bs, uint64_t ds);
bool vive_sws_lane_join(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                        const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t w, uint64_t h, uint64_t a0, uint64_t b0, uint64_t d0,
                        uint64_t as, uint64_t bs, uint64_t ds, uint64_t am, uint64_t an,
                        uint64_t bm, uint64_t bn, uint64_t profile);
bool vive_sws_lane_split(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t w, uint64_t h, uint64_t s0, uint64_t a0, uint64_t b0,
                         uint64_t ss, uint64_t as, uint64_t bs, uint64_t m0, uint64_t n0,
                         uint64_t m1, uint64_t n1, uint64_t ach, uint64_t bch, uint64_t profile);
bool vive_sws_deinterleave_bytes(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                 uint64_t w, uint64_t h, uint64_t s0, uint64_t a0, uint64_t b0,
                                 uint64_t ss, uint64_t as, uint64_t bs);
bool vive_sws_planar2x(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t middle, uint64_t shared, uint64_t w, uint64_t h,
                       uint64_t visible, uint64_t s0, uint64_t d0, uint64_t ss, uint64_t ds, uint64_t mmx);
#endif
