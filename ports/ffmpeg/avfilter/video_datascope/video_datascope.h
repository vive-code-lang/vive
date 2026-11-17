/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VIDEO_DATASCOPE_H
#define VIVE_VIDEO_DATASCOPE_H
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

bool vds_flip_plane(uint64_t, uint64_t, uint64_t);
bool vive_datascope_flip(uint64_t x0, uint64_t x1, uint64_t x2);
bool vds_fill(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vds_glyph(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vds_run_slices(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_datascope_layout(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9);
bool vds_sampling(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vds_save_color(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vds_shifts(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_datascope_pick(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_datascope_reverse(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4);
bool vive_datascope_samples(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vds_pixel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_datascope_slice(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16);
bool vive_datascope_text(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5);
#endif
