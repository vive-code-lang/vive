/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_DISPLAY_H
#define VIVE_AVUTIL_DISPLAY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

bool vive_display_rotation_get(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_display_rotation_set(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_display_matrix_flip(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
static inline double ff_vive_display_double(uint64_t x)
{
    double v;
    memcpy(&v, &x, sizeof(v));
    return v;
}
static inline uint64_t ff_vive_display_bits(double v)
{
    uint64_t x;
    memcpy(&x, &v, sizeof(x));
    return x;
}
#endif
