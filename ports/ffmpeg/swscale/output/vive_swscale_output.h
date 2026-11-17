/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_OUTPUT_H
#define VIVE_SWSCALE_OUTPUT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_out_plane_single(const uint8_t *, size_t, const uint8_t *, size_t,
                               uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_out_plane_rows(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                             uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_out_add_tap(const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_output_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint8_t *, size_t);
bool ff_vive_sws_output_sample(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
