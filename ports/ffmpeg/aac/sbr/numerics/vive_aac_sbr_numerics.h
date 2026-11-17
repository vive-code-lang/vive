/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_SBR_NUMERICS_H
#define VIVE_AAC_SBR_NUMERICS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "vive_aac_sbr_gain.h"
#include "vive_aac_sbr_assembly.h"

bool vive_aac_sbr_dequant_float(uint64_t, uint64_t, uint64_t);
bool vive_aac_sbr_dequant_fixed(uint64_t, uint64_t, uint64_t);
bool ff_vive_sbr_dequant_float_plane(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sbr_dequant_fixed_plane(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_sbr_dequant_plane(const uint8_t *, size_t, const uint8_t *, size_t,
                                const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_chirp(const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t);
bool ff_vive_sbr_corr_float(uint64_t, uint64_t, uint8_t *, size_t);
bool ff_vive_sbr_corr_fixed(uint64_t, uint64_t, uint8_t *, size_t);
bool vive_aac_sbr_inverse_float(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                uint64_t, uint64_t, uint64_t);
bool vive_aac_sbr_inverse_fixed(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                uint64_t, uint64_t, uint64_t);
#endif
