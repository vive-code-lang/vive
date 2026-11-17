/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "span.h"
#include "metrics_api.h"

typedef struct MeTileJob {
    me_cmp_func score;
    MPVEncContext *ctx;
    const uint8_t *a, *b;
    ptrdiff_t stride;
} MeTileJob;

bool ff_vive_me_tile(uint64_t handle, uint64_t x, uint64_t y, uint64_t *result)
{
    const MeTileJob *job = (const MeTileJob *)(uintptr_t)handle;
    ptrdiff_t offset = (ptrdiff_t)y * job->stride + x;
    *result = (uint32_t)job->score(job->ctx, job->a + offset, job->b + offset, job->stride, 8);
    return true;
}

static inline int me_tile_score(me_cmp_func score, ME_CMP_ARGS)
{
    MeTileJob job = {score, ctx, a, b ? b : a, stride};
    uint64_t result;
    vive_me_metric_tiles((uintptr_t)&job, h, &result);
    return (int32_t)result;
}

static int zero_cmp(ME_CMP_ARGS)
{
    uint64_t result;
    vive_me_zero(&result);
    return result;
}

static inline int me_coefficient_sum(const int16_t *block, uint64_t ceiling)
{
    uint64_t result;
    vive_me_coeff_abs((const uint8_t *)block, 64 * sizeof(*block), HAVE_BIGENDIAN, ceiling, &result);
    return result;
}

static int sum_abs_dctelem_c(const int16_t *block) { return me_coefficient_sum(block, UINT64_MAX); }

static inline int me_hadamard_score(const uint8_t *a, const uint8_t *b, ptrdiff_t stride,
                                    int intra, uint64_t ceiling)
{
    MePixelSpan p = me_pixel_span(a, stride, 8, 8);
    MePixelSpan q = me_pixel_span(intra ? a : b, stride, 8, 8);
    uint8_t work[128];
    uint64_t result;
    vive_me_hadamard(p.data, p.bytes, q.data, q.bytes, work, sizeof(work), p.origin,
                     stride, intra, ceiling, &result);
    return result;
}

static int hadamard8_diff8x8_c(ME_CMP_ARGS) { return me_hadamard_score(a, b, stride, 0, UINT64_MAX); }
static int hadamard8_intra8x8_c(ME_CMP_ARGS) { return me_hadamard_score(a, b, stride, 1, UINT64_MAX); }

#if ARCH_X86 && HAVE_X86ASM
static int sum_abs_dctelem_saturated(const int16_t *block) { return me_coefficient_sum(block, UINT16_MAX); }
static int hadamard8_diff8x8_saturated(ME_CMP_ARGS) { return me_hadamard_score(a, b, stride, 0, UINT16_MAX); }
#endif
