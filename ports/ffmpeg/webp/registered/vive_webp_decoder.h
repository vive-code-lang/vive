/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WEBP_DECODER_H
#define VIVE_WEBP_DECODER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_webp_registered_alpha(const uint8_t *, size_t, uint8_t *, size_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_webp_decoder_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_webp_blit_rows(const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_webp_vp8_plane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_webp_vp8_raster(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
