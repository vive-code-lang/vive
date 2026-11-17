/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_GAIN_H
#define VIVE_AAC_GAIN_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_usac_offsets(const uint8_t *, size_t, uint64_t, uint64_t,
                           const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_usac_complex(const uint8_t *, size_t, uint64_t, uint64_t, const uint8_t *, size_t,
                           uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                           const uint8_t *, size_t, const uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *);
typedef bool ViveAACCoupling(const uint8_t *, size_t, uint64_t, uint64_t, const uint8_t *, size_t,
                             const uint8_t *, size_t, uint8_t *, size_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t *, uint64_t *);
extern ViveAACCoupling vive_aac_coupling_float, vive_aac_coupling_fixed;
bool ff_vive_aac_coupling_pow(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_aac_alpha_native(uint64_t, uint64_t, uint64_t *);
#endif
