/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PSDSP_X86_H
#define VIVE_PSDSP_X86_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_psdsp_x86_select(uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_psdsp_x86_filter(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                               const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_psdsp_energy_x86(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_psdsp_interpolate_x86(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                    const uint8_t *, size_t, const uint8_t *, size_t,
                                    uint64_t, uint64_t, uint64_t);
#endif
