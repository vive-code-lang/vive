/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_PSNEON_H
#define VIVE_AAC_PSNEON_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_psneon_select(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_psneon_count(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_psneon_energy(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_psneon_scale(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t);
bool vive_aac_psneon_deinterleave(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_psneon_filter(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                            const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_psneon_interpolate(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                 const uint8_t *, size_t, const uint8_t *, size_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t);

#endif
