/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ALS_TRANSFORM_EXPORTS_H
#define VIVE_ALS_TRANSFORM_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_als_channel_data(uint64_t x0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t *result0, uint64_t *result1);
bool vive_als_float_bits(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_als_float_frame(uint64_t x0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t *result0, uint64_t *result1);
bool vive_als_float_plane(uint64_t x0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint8_t *p5, size_t n5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3);
bool vive_als_mlz_clear(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2);
bool vive_als_mlz_decode(uint64_t x0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result0, uint64_t *result1);
bool vive_als_mlz_open(uint64_t x0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t *result);
bool vive_als_plane_shape(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t *result0, uint64_t *result1);
bool vive_als_restore_channels(uint64_t x0, uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t *result);

bool ff_vive_als_correlation_bind(uint64_t, uint64_t, uint64_t);
bool ff_vive_als_correlation_message(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_als_float_acf(uint64_t, uint64_t, uint64_t);
bool ff_vive_als_float_error(uint64_t, uint64_t, uint64_t);
bool ff_vive_als_float_flush(uint64_t);
bool ff_vive_als_float_order(uint64_t, uint64_t *);
bool ff_vive_als_float_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_als_float_select(uint64_t, uint64_t);
bool ff_vive_als_float_shape(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_als_float_unpack(uint64_t, uint64_t, uint8_t *, size_t, uint64_t *, uint64_t *);
bool ff_vive_als_mlz_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_als_mlz_message(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
