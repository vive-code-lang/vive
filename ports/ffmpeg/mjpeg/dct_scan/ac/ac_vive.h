/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MJPEG_AC_SCAN_H
#define VIVE_MJPEG_AC_SCAN_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_jscan_start_band(uint64_t, uint64_t);
bool ff_vive_jscan_restart_ac(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_jscan_first_block(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_jscan_refine_block(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_jscan_invalid_band(uint64_t, uint64_t, uint64_t);
bool ff_vive_jscan_invalid_block(uint64_t, uint64_t, uint64_t);
bool ff_vive_jscan_plane(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_jscan_incomplete(uint64_t, uint64_t);
bool ff_vive_jscan_put(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_jscan_shift(uint64_t, uint64_t, uint64_t);
bool vive_mjpeg_scan_progressive_ac(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                    uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mjpeg_scan_progressive_idct(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
