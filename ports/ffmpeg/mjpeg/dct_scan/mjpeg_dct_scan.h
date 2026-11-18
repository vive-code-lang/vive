/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MJPEG_DCT_SCAN_H
#define VIVE_FFMPEG_MJPEG_DCT_SCAN_H
#include "jpeg_restart.h"
#include "ac_vive.h"
#include <stddef.h>

bool ff_vive_mjpeg_mask_init(uint64_t, uint64_t);
bool ff_vive_mjpeg_mask_bit(uint64_t, uint64_t *);
bool ff_vive_mjpeg_mark_dc(uint64_t, uint64_t);
bool ff_vive_mjpeg_start_field(uint64_t, uint64_t *);
bool ff_vive_mjpeg_advance_restart(uint64_t, uint64_t *);
bool ff_vive_mjpeg_unescape(uint64_t, uint64_t *);
bool ff_vive_mjpeg_align(uint64_t);
bool ff_vive_mjpeg_reset_dc(uint64_t, uint64_t, uint64_t);
bool ff_vive_mjpeg_remaining(uint64_t, uint64_t *);
bool ff_vive_mjpeg_copy(uint64_t, uint64_t, uint64_t);
bool ff_vive_mjpeg_block(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mjpeg_put_block(uint64_t, uint64_t, uint64_t);
bool ff_vive_mjpeg_shift_at(uint64_t, uint64_t, uint64_t);
bool ff_vive_mjpeg_dc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mjpeg_refine_dc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mjpeg_bad_block(uint64_t, uint64_t, uint64_t);
bool ff_vive_mjpeg_bad_mask(uint64_t);
bool ff_vive_mjpeg_overread(uint64_t, uint64_t);
bool ff_vive_mjpeg_trace_block(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mjpeg_cursor(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mjpeg_previous(uint64_t, uint64_t *);
bool ff_vive_mjpeg_flip(uint64_t);

bool vive_mjpeg_dct_shift_block(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_mjpeg_dct_reference_block(const uint8_t *, size_t, uint8_t *, size_t,
                                    uint64_t, uint64_t, uint64_t);
bool vive_mjpeg_dct_scan(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *);
#endif
