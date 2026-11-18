/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_PS_RECONSTRUCTION_H
#define VIVE_AAC_PS_RECONSTRUCTION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "vive_aac_psdsp.h"
#include "vive_aac_ps_tables_float.h"
#include "vive_aac_ps_tables_fixed.h"

#define VIVE_PSR_READ const uint8_t *, size_t
#define VIVE_PSR_WRITE uint8_t *, size_t
#define VIVE_PS_RECONSTRUCTION(kind) \
bool vive_aac_ps_apply_##kind(uint64_t, uint64_t, uint64_t); \
bool vive_aac_ps_hybrid_analysis_##kind(uint64_t, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_READ, VIVE_PSR_READ, uint64_t, uint64_t, uint64_t); \
bool vive_aac_ps_hybrid_synthesis_##kind(uint64_t, VIVE_PSR_WRITE, VIVE_PSR_READ, uint64_t, uint64_t, uint64_t); \
bool vive_aac_ps_decorrelation_##kind(uint64_t, VIVE_PSR_READ, VIVE_PSR_READ, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_WRITE, uint64_t, uint64_t, uint64_t); \
bool ff_psr_##kind##_squares(uint64_t, VIVE_PSR_WRITE, VIVE_PSR_READ); \
bool ff_psr_##kind##_allpass(uint64_t, VIVE_PSR_WRITE, VIVE_PSR_READ, VIVE_PSR_WRITE, VIVE_PSR_READ, uint64_t, uint64_t, uint64_t); \
bool ff_psr_##kind##_delay_filter(uint64_t, VIVE_PSR_WRITE, VIVE_PSR_READ, VIVE_PSR_READ); \
bool vive_aac_ps_stereo_##kind(uint64_t, VIVE_PSR_READ, VIVE_PSR_WRITE, VIVE_PSR_WRITE, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t); \
bool vive_aac_ps_prior_matrix_##kind(VIVE_PSR_WRITE, uint64_t, uint64_t, uint64_t, uint64_t); \
bool vive_aac_ps_make_matrix_##kind(VIVE_PSR_READ, VIVE_PSR_READ, VIVE_PSR_READ, VIVE_PSR_READ, VIVE_PSR_READ, VIVE_PSR_READ, VIVE_PSR_READ, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_WRITE, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t); \
bool vive_aac_ps_apply_matrix_##kind(uint64_t, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_READ, VIVE_PSR_READ, VIVE_PSR_READ, VIVE_PSR_READ, VIVE_PSR_READ, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t); \
bool ff_psr_##kind##_prior_matrix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t); \
bool ff_psr_##kind##_make_matrix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t); \
bool ff_psr_##kind##_apply_matrix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t); \
bool ff_psr_##kind##_interpolate(uint64_t, VIVE_PSR_WRITE, VIVE_PSR_WRITE, VIVE_PSR_READ, VIVE_PSR_READ, uint64_t, uint64_t); \
bool ff_psr_##kind##_filter_bank(uint64_t, VIVE_PSR_WRITE, VIVE_PSR_READ, uint64_t, uint64_t, uint64_t); \
bool ff_psr_##kind##_interleave(uint64_t, VIVE_PSR_WRITE, VIVE_PSR_READ, uint64_t, uint64_t, uint64_t); \
bool ff_psr_##kind##_deinterleave(uint64_t, VIVE_PSR_WRITE, VIVE_PSR_READ, uint64_t, uint64_t, uint64_t); \
bool ff_psr_##kind##_clear_delay(uint64_t, uint64_t, uint64_t, uint64_t); \
bool ff_psr_##kind##_analyze(uint64_t); \
bool ff_psr_##kind##_decorrelate(uint64_t); \
bool ff_psr_##kind##_mix_stereo(uint64_t); \
bool ff_psr_##kind##_synthesize(uint64_t, uint64_t)
VIVE_PS_RECONSTRUCTION(float);
VIVE_PS_RECONSTRUCTION(fixed);
#undef VIVE_PS_RECONSTRUCTION
#undef VIVE_PSR_READ
#undef VIVE_PSR_WRITE
#endif
