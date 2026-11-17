/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_SBRDSP_RVV_H
#define VIVE_AAC_SBRDSP_RVV_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_aac_sbrdsp_rvv_select(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_sbrdsp_rvv_sum(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_aac_sbrdsp_rvv_corr(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t);
bool vive_aac_sbrdsp_rvv_gen(uint8_t *, size_t, const uint8_t *, size_t,
                             const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_rvv_noise(uint8_t *, size_t, const uint8_t *, size_t,
                               const uint8_t *, size_t, const uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
