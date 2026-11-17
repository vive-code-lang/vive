/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VVC_INTERPOLATION_ADAPTER_H
#define FF_VVC_INTERPOLATION_ADAPTER_H
#include "libavutil/avassert.h"
#ifdef VIVE_VVC_FIR_LOCAL
#include VIVE_VVC_FIR_LOCAL
#else
#include "vvc_interpolation.h"
#endif

typedef struct FFVVCFIRTarget {
    uint8_t *data;
    uint64_t n, origin;
    ptrdiff_t stride;
    int w, h, depth, mode, denom, weight, offset;
} FFVVCFIRTarget;

bool ff_vvc_fir_finish(uint64_t job, const uint8_t *prediction, size_t size)
{
    const FFVVCFIRTarget *t = (const FFVVCFIRTarget *)(uintptr_t)job;
    return vive_vvc_fir_compose(prediction, size, t->data - t->origin, t->n, t->origin, t->stride,
                               t->w, t->h, t->depth, HAVE_BIGENDIAN, t->mode, t->denom, t->weight, t->offset);
}

static void ff_vvc_fir(uint8_t *dst, ptrdiff_t ds, const uint8_t *src, ptrdiff_t ss,
                       int h, int w, int depth, int taps, int mx, int my, const int8_t *hf, const int8_t *vf,
                       int mode, int denom, int weight, int offset)
{
    uint8_t tmp[(MAX_PB_SIZE + 7) * MAX_PB_SIZE * sizeof(int16_t)];
    uint8_t pred[MAX_PB_SIZE * MAX_PB_SIZE * sizeof(int32_t)];
    uint64_t back, n, first;
    FFVVCFIRTarget target = { .data = dst, .stride = ds, .w = w, .h = h, .depth = depth,
                              .mode = mode, .denom = denom, .weight = weight, .offset = offset };
    av_assert0(vive_vvc_fir_windows(ss, ds, w, h, depth, taps, mx, my, mode,
                                     &back, &n, &first, &target.origin, &target.n));
    av_assert0(vive_vvc_fir_block((uintptr_t)&target, src - back, n, (const uint8_t *)hf, taps * mx,
                                   (const uint8_t *)vf, taps * my, tmp, sizeof(tmp), pred, sizeof(pred),
                                   first, ss, w, h, depth, HAVE_BIGENDIAN, taps, mx, my));
}
#endif
