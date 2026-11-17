/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SINC_SOURCE_H
#define VIVE_SINC_SOURCE_H
#include "vive_fir_stream.h"

VIVE_FIR_API(sincsrc);
bool vsinc_logf(uint64_t, uint64_t *);
bool vsinc_magnitude_log(uint64_t, uint64_t *);
bool vsinc_powf(uint64_t, uint64_t, uint64_t *);
bool vsinc_ceilf(uint64_t, uint64_t *);
bool vsinc_sinf(uint64_t, uint64_t *);
bool vsinc_sqrtf(uint64_t, uint64_t *);
bool vsinc_bessel(uint64_t, uint64_t *);
bool vsinc_atan2f(uint64_t, uint64_t, uint64_t *);
bool vsinc_expf(uint64_t, uint64_t *);
bool vsinc_exp(uint64_t, uint64_t *);
bool vsinc_sincosf(uint64_t, uint64_t *, uint64_t *);
bool vsinc_transform(uint8_t *, size_t, uint64_t, uint64_t);

bool vive_sinc_plan(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                    uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_sinc_taps(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_sinc_combine(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sinc_sizes(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_sinc_phase(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                     uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_sinc_extract(const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
