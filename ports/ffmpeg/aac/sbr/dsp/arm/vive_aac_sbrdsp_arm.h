/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_SBRDSP_ARM_H
#define VIVE_AAC_SBRDSP_ARM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_sbrdsp_arm_enabled(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbrdsp_arm_span(uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbrdsp_arm_sum_bands(uint8_t *, size_t, uint64_t);
bool vive_aac_sbrdsp_arm_sum(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_aac_sbrdsp_arm_butterfly(uint8_t *, size_t, const uint8_t *, size_t,
                                    const uint8_t *, size_t, uint64_t);
bool vive_aac_sbrdsp_arm_corr(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_aac_sbrdsp_arm_hf_gain(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                 uint64_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_arm_hf_gen(uint8_t *, size_t, const uint8_t *, size_t,
                                const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_arm_hf_noise(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                  const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
