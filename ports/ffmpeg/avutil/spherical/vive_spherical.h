/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_SPHERICAL_H
#define VIVE_AVUTIL_SPHERICAL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_spherical_name(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_spherical_from_name(const uint8_t *, size_t, const uint8_t *, size_t,
                              const uint8_t *, size_t, uint64_t *);
bool vive_spherical_defaults(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_spherical_tile(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
