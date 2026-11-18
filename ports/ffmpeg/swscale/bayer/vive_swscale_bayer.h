/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_BAYER_H
#define VIVE_SWSCALE_BAYER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_bayer_run(uint64_t job, const uint8_t *, size_t, uint64_t width, uint64_t rows,
                        uint64_t output_bytes, uint64_t drop_bits, uint64_t native_big,
                        uint64_t red, uint64_t shared);
bool vive_sws_bayer_tile(const uint8_t *, size_t, uint64_t base, uint64_t pitch, uint64_t unit,
                         uint64_t big, uint64_t red, uint64_t interior,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_bayer_load(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_bayer_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_bayer_channel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t);
#endif
