/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_RANGE_H
#define VIVE_SWS_RANGE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_sws_range_setup(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_sws_range_plane(uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t);
#endif
