/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FITS_NUMERIC_H
#define VIVE_FITS_NUMERIC_H
#include "ambient_f64.h"
#if defined(__x86_64__)
#include <emmintrin.h>
#endif

/* FITS image arithmetic uses the calling thread's native FP environment. */
static inline bool ff_fits_nearest_inexact(uint64_t *out)
{
    *out = vv_ieee_admitted() && fetestexcept(FE_INEXACT);
    return true;
}
static inline bool ff_fits_standard_fp(uint64_t *out)
{
    *out = vv_ieee_admitted();
    return true;
}
static inline bool ff_fits_from_i64(uint64_t value, uint64_t *out)
{
    *out = vv_ieee_bits64((double)(int64_t)value);
    return true;
}
static inline bool ff_fits_widen(uint64_t bits, uint64_t *out)
{
    *out = vv_ieee_bits64((double)vv_ieee_f32(bits));
    return true;
}
static inline bool ff_fits_less(uint64_t a, uint64_t b, uint64_t *out)
{
    *out = vv_ieee_lt64(vv_ieee_f64(a), vv_ieee_f64(b));
    return true;
}
static inline bool ff_fits_round(uint64_t bits, uint64_t *out)
{
#if defined(__x86_64__)
    *out = _mm_cvtsd_si64(_mm_set_sd(vv_ieee_f64(bits)));
#else
    *out = (uint64_t)(int64_t)lrint(vv_ieee_f64(bits));
#endif
    return true;
}
#endif
