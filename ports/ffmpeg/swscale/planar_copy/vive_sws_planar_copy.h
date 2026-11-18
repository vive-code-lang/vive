/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_PLANAR_COPY_H
#define VIVE_SWS_PLANAR_COPY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_sws_quantize_plane(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                             uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_fill_plane(uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_copy_active(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
