/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_GBR_H
#define VIVE_SWSCALE_GBR_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_gbr_lookup(const uint8_t *, size_t, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *, size_t,
                         const uint8_t *, size_t, uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t sub, uint64_t width, uint64_t height,
                         uint64_t y0, uint64_t u0, uint64_t v0,
                         uint64_t g0, uint64_t b0, uint64_t r0,
                         uint64_t ys, uint64_t us, uint64_t vs,
                         uint64_t gs, uint64_t bs, uint64_t rs);

bool vive_sws_gbr_direct(const uint8_t *, size_t, const uint8_t *, size_t,
                         const uint8_t *, size_t, uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t kind, uint64_t sub, uint64_t chroma_step,
                         uint64_t width, uint64_t height,
                         uint64_t y0, uint64_t u0, uint64_t v0,
                         uint64_t g0, uint64_t b0, uint64_t r0,
                         uint64_t ys, uint64_t us, uint64_t vs,
                         uint64_t gs, uint64_t bs, uint64_t rs,
                         uint64_t cy, uint64_t rv, uint64_t bu, uint64_t gu, uint64_t gv, uint64_t offset);
bool vive_sws_gbr_order(uint64_t job, const uint8_t *table, size_t size, const uint8_t *entries,
                        size_t entries_size, uint64_t kind, uint64_t sub, uint64_t step,
                        uint64_t width, uint64_t height, uint64_t cy, uint64_t rv, uint64_t bu,
                        uint64_t gu, uint64_t gv, uint64_t bias);
#endif
