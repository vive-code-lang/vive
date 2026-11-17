/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_DCA_FIXED_LOCAL
#include VIVE_DCA_FIXED_LOCAL
#else
#include "dca_fixed.h"
#endif

/* The value inputs are C signed integers widened to the Vive word ABI.
 * These pure arithmetic procedures always publish one result. */
static inline int32_t norm__(int64_t a, int bits)
{
    uint64_t out;
    vive_dca_normalize(a, bits, &out);
    return (int32_t)out;
}

static inline int32_t mul__(int32_t a, int32_t b, int bits)
{
    uint64_t out;
    vive_dca_multiply(a, b, bits, &out);
    return (int32_t)out;
}

#define DCA_NORM(N) static inline int32_t norm##N(int64_t a) \
    { uint64_t out; vive_dca_norm##N(a, &out); return (int32_t)out; }
#define DCA_PRODUCT(N) static inline int32_t mul##N(int32_t a, int32_t b) \
    { uint64_t out; vive_dca_mul##N(a, b, &out); return (int32_t)out; }
VIVE_DCA_NORMS(DCA_NORM)
VIVE_DCA_PRODUCTS(DCA_PRODUCT)
#undef DCA_NORM
#undef DCA_PRODUCT

static inline int32_t clip23(int32_t a)
{
    uint64_t out;
    vive_dca_clip23(a, &out);
    return (int32_t)out;
}
