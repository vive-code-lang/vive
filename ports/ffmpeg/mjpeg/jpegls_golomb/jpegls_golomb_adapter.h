/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_JPEGLS_GOLOMB_LOCAL
#include VIVE_JPEGLS_GOLOMB_LOCAL
#else
#include "jpegls_golomb_vive.h"
#endif

static inline int vive_jls_k(const JLSState *s, int q, int run_type)
{
    uint64_t k;
    if (!vive_jls_golomb_k(s->N[q], s->A[q], run_type, &k))
        return -1;
    return (int)k;
}

