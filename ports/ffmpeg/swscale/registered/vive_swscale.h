/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_H
#define VIVE_SWSCALE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_copy_plane(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_rgb_overlap(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_transfer_channel(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_copy_lane(const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t);
bool vive_sws_unpack_palette(const uint8_t *, size_t, const uint8_t *, size_t,
                             const uint8_t *, size_t, const uint8_t *, size_t,
                             uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t);
bool vive_sws_horizontal(const uint8_t *, size_t, const uint8_t *, size_t,
                         const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_add_tap(const uint8_t *, size_t, uint8_t *, size_t,
                      uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_vertical_single(const uint8_t *, size_t, const uint8_t *, size_t,
                              uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_vertical(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                       uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_visit_tap(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint8_t *, size_t);
#endif
