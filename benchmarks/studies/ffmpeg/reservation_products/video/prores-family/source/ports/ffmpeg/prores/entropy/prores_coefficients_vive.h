/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_COEFFICIENTS_H
#define VIVE_PRORES_COEFFICIENTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_prores_dc_coefficients(const uint8_t *, size_t, uint8_t *, size_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_prores_ac_coefficients(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
#endif
