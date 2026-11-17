/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CELP_POLE_API_H
#define VIVE_CELP_POLE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_celp_all_pole(const uint8_t *, size_t, const uint8_t *, size_t,
                        const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t);
bool vive_celp_disjoint(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
