/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_NOISE_H
#define VIVE_AAC_NOISE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_pulse_read(const uint8_t *,size_t,uint64_t,uint64_t,const uint8_t *,size_t,uint64_t,
    uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
typedef bool ViveAACPulse(const uint8_t *,size_t,const uint8_t *,size_t,uint64_t,const uint8_t *,size_t,
    const uint8_t *,size_t,uint64_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t);
extern ViveAACPulse vive_aac_pulse_float,vive_aac_pulse_fixed;
bool vive_aac_noise_fixed(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool vive_aac_noise_float(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool ff_vive_aac_noise_float_power(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool ff_vive_aac_noise_fixed_power(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool ff_vive_aac_noise_float_scale(uint64_t, uint8_t *, size_t, uint64_t);
#endif
