/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_COUPLING_H
#define VIVE_AAC_COUPLING_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Bit zero selects a fused multiply-add in the source-selected callback. */
enum ViveAACFmacProfile {
    VIVE_CCE_SCALAR_SPLIT=0, VIVE_CCE_SCALAR_FUSED=1,
    VIVE_CCE_SSE=2, VIVE_CCE_AVX=4, VIVE_CCE_FMA3=7, VIVE_CCE_NEON=9
};

bool vive_aac_cce_header(const uint8_t *, size_t, uint64_t, uint64_t,
                         uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_cce_target(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *);
typedef bool ViveAACCouplingBands(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                  const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
typedef bool ViveAACCouplingSpan(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t);
ViveAACCouplingBands vive_aac_cce_dependent, vive_aac_cce_dependent_fixed;
ViveAACCouplingSpan vive_aac_cce_span, vive_aac_cce_span_fixed;
#endif
