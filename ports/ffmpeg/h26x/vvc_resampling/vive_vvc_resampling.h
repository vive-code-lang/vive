/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_RESAMPLING_H
#define VIVE_VVC_RESAMPLING_H
#include <stdbool.h>
#include <stdint.h>
bool vive_vpr_window(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_vpr_ratio(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vpr_position(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t *, uint64_t *);
#endif
