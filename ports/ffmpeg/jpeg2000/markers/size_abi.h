/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_J2KM_SIZE_ABI_H
#define VIVE_J2KM_SIZE_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_j2km_size_image(uint64_t ctx, uint64_t profile, uint64_t width, uint64_t height,
                             uint64_t x, uint64_t y, uint64_t tw, uint64_t th,
                             uint64_t tx, uint64_t ty, uint64_t *bad);
bool ff_vive_j2km_size_count(uint64_t ctx, uint64_t n);
bool ff_vive_j2km_size_channel(uint64_t ctx, uint64_t i, uint64_t *definition);
bool ff_vive_j2km_size_define(uint64_t ctx, uint64_t i, uint64_t definition);
bool ff_vive_j2km_size_sample(uint64_t ctx, uint64_t i, uint64_t depth, uint64_t sign,
                              uint64_t dx, uint64_t dy, uint64_t precision);
bool ff_vive_j2km_size_grid(uint64_t ctx, uint64_t columns, uint64_t rows);
bool ff_vive_j2km_size_tiles(uint64_t ctx, uint64_t n, uint64_t *allocated);
bool ff_vive_j2km_size_tile_components(uint64_t ctx, uint64_t i, uint64_t n, uint64_t *allocated);
bool ff_vive_j2km_size_picture(uint64_t ctx, uint64_t width, uint64_t height, uint64_t *status);
bool ff_vive_j2km_size_formats(uint64_t group, uint64_t *count);
bool ff_vive_j2km_size_candidate(uint64_t group, uint64_t i, uint64_t *format);
bool ff_vive_j2km_size_descriptor(uint64_t format, uint64_t *components, uint64_t *depths,
                                  uint64_t *subsampling, uint64_t *paletted);
bool ff_vive_j2km_size_choose(uint64_t ctx, uint64_t format);
bool ff_vive_j2km_size_accepted(uint64_t ctx, uint64_t precision);
bool ff_vive_j2km_size_report(uint64_t ctx, uint64_t reason, uint64_t a, uint64_t b);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_j2km_siz(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t *result0, uint64_t *result1);
#endif
#endif
