/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MJPEG_COEFFICIENTS_H
#define VIVE_MJPEG_COEFFICIENTS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_jdct_symbol(uint64_t, uint64_t, uint64_t *);
bool ff_vive_jdct_bits(uint64_t, uint64_t, uint64_t *);
bool ff_vive_jdct_tail(uint64_t, uint64_t, uint64_t *);
bool ff_vive_jdct_publish(uint64_t);
bool ff_vive_jdct_set_predictor(uint64_t, uint64_t);
bool ff_vive_jdct_report(uint64_t, uint64_t, uint64_t);

bool vive_mjpeg_dct_dc(uint64_t, uint64_t *);
bool vive_mjpeg_dct_sequential(uint64_t, uint8_t *, size_t, const uint8_t *, size_t,
                               const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_mjpeg_dct_initial_dc(uint64_t, uint8_t *, size_t, const uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t);
bool vive_mjpeg_dct_refine_dc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
typedef bool ViveMJPEGAC(uint64_t, uint8_t *, size_t, const uint8_t *, size_t,
                        const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t *, uint64_t *);
extern ViveMJPEGAC vive_mjpeg_dct_first_ac, vive_mjpeg_dct_refine_ac;
#endif
