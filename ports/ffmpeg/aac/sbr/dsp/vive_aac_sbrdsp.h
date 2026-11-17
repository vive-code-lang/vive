/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_SBRDSP_H
#define VIVE_AAC_SBRDSP_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_aac_sbrdsp_corr_fixed(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_aac_sbrdsp_corr_float(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_deint_bfly(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_deint_neg(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_hf_gain_fixed(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_hf_gain_float(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_hf_gen_fixed(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_hf_gen_float(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_hf_noise_fixed(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_aac_sbrdsp_hf_noise_float(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_neg_odd(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_post_shuffle(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_pre_shuffle(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_sum_bands(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_sbrdsp_sum_fixed(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_aac_sbrdsp_sum_float(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *result);
#endif
