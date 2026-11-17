/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_POWER_PLANES_H
#define VIVE_SWS_POWER_PLANES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_sws_power_plane(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_power_yuv_422(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
