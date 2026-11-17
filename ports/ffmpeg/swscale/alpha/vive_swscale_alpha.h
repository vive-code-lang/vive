/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_ALPHA_H
#define VIVE_SWSCALE_ALPHA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_alpha_blend(uint64_t job, uint64_t width, uint64_t height, uint64_t start,
                          uint64_t rows, uint64_t chroma_width, uint64_t hshift,
                          uint64_t vshift, uint64_t planar, uint64_t planes);
bool ff_vive_sws_alpha_bind(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t);
bool vive_sws_alpha_row(const uint8_t *, size_t, const uint8_t *, size_t,
                        const uint8_t *, size_t, const uint8_t *, size_t,
                        const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t sm, uint64_t ss, uint64_t am, uint64_t az,
                        uint64_t nm, uint64_t nz, uint64_t width, uint64_t lum_w, uint64_t phase,
                        uint64_t depth, uint64_t big, uint64_t native_big, uint64_t components,
                        uint64_t packed, uint64_t first, uint64_t neutral, uint64_t checker,
                        uint64_t pair, uint64_t below);
#endif
