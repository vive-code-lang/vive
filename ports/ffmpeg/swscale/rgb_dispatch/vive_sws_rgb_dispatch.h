/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_RGB_DISPATCH_H
#define VIVE_SWS_RGB_DISPATCH_H
#include <stdbool.h>
#include <stdint.h>

bool vive_sws_rgb_select(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t *);
bool vive_sws_rgb_slice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rgb_mark(uint64_t, uint64_t);
bool ff_vive_rgb_run(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_rgb_pixel(uint64_t, uint64_t, uint64_t);
bool ff_vive_rgb_overlap(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rgb_bounds(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
