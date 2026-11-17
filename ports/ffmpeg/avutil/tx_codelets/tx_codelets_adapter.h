/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "vive_tx_codelets.h"

#if defined(TX_FLOAT)
#define VIVE_TX_ROOT(fn) fn ## _f32
#elif defined(TX_DOUBLE)
#define VIVE_TX_ROOT(fn) fn ## _f64
#else
#define VIVE_TX_ROOT(fn) fn ## _q31
#endif
#include "factors.h"
#include "full_imdct_adapter.h"
#include "mdct_fft_adapter.h"

static av_always_inline void vive_tx_radix(TXComplex *dst, const TXComplex *src, int len,
                                          const TXSample *cosine, size_t entries)
{
    size_t size = len * sizeof(*dst);
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_pow2)(dst == src ? NULL : (const uint8_t *)src,
                                              dst == src ? 0 : size, (const uint8_t *)cosine,
                                              entries * sizeof(*cosine), (uint8_t *)dst, size,
                                              len, HAVE_BIGENDIAN));
}

typedef struct ViveTxDestination {
    uint8_t *base;
    size_t bytes, first;
} ViveTxDestination;

/* A negative stride starts at the high end of the caller's writable range. */
static ViveTxDestination vive_tx_destination(TXComplex *out, size_t count, ptrdiff_t step)
{
    ptrdiff_t last = (ptrdiff_t)(count - 1) * step;
    ptrdiff_t low = FFMIN(0, last), high = FFMAX(0, last);
    return (ViveTxDestination){ (uint8_t *)(out + low), (high - low + 1) * sizeof(*out), -low };
}

static void vive_tx_direct(AVTXContext *s, TXComplex *dst, const TXComplex *src, ptrdiff_t stride,
                           const TXComplex *table)
{
    ptrdiff_t step = stride / (ptrdiff_t)sizeof(*dst);
    size_t len = s->len;
    ViveTxDestination out = vive_tx_destination(dst, len, step);
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_direct)((const uint8_t *)src, len * sizeof(*src),
                                               (const uint8_t *)table, table ? len * len * sizeof(*table) : 0,
                                               out.base, out.bytes, len, s->inv, step, out.first, HAVE_BIGENDIAN));
}

typedef struct ViveTxRun {
    AVTXContext *s;
    TXComplex *src, *dst;
} ViveTxRun;

static TXComplex *vive_tx_span(ViveTxRun *run, unsigned region)
{
    switch (region) {
    case 0: return run->src;
    case 1: return run->dst;
    case 2: return run->s->tmp;
    default: return run->s->exp;
    }
}

bool VIVE_TX_ROOT(vive_tx_gather)(uint64_t opaque, uint64_t source, uint64_t target, uint64_t mapping,
                                 uint64_t start, uint64_t count, uint64_t step)
{
    ViveTxRun *run = (ViveTxRun *)(uintptr_t)opaque;
    const int *map = mapping == 0 ? run->s->sub[0].map :
                     mapping == 1 ? run->s->map : run->s->map + run->s->len;
    ViveTxDestination out = vive_tx_destination(vive_tx_span(run, target), count, (ptrdiff_t)step);
    return vive_tx_fft_gather((const uint8_t *)vive_tx_span(run, source), run->s->len * sizeof(TXComplex),
                              (const uint8_t *)(map + start), count * sizeof(*map), out.base, out.bytes,
                              count, sizeof(TXComplex), out.first, step, HAVE_BIGENDIAN);
}

bool VIVE_TX_ROOT(vive_tx_cycles)(uint64_t opaque)
{
    ViveTxRun *run = (ViveTxRun *)(uintptr_t)opaque;
    AVTXContext *s = run->s;
    size_t map_bytes = s->len * sizeof(*s->map);
    return vive_tx_fft_cycles((const uint8_t *)s->sub[0].map, map_bytes, (const uint8_t *)s->map,
                              map_bytes, (uint8_t *)run->src, s->len * sizeof(TXComplex),
                              sizeof(TXComplex), HAVE_BIGENDIAN);
}

bool VIVE_TX_ROOT(vive_tx_child)(uint64_t opaque, uint64_t which, uint64_t target, uint64_t out_index,
                                uint64_t source, uint64_t in_index, uint64_t stride)
{
    ViveTxRun *run = (ViveTxRun *)(uintptr_t)opaque;
    run->s->fn[which](&run->s->sub[which], vive_tx_span(run, target) + out_index,
                      vive_tx_span(run, source) + in_index, (ptrdiff_t)stride);
    return true;
}

static void vive_tx_permute(AVTXContext *s, void *dst, void *src, ptrdiff_t stride, int cycles)
{
    ViveTxRun run = { s, src, dst };
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_permute)((uintptr_t)&run, cycles, !!(s->flags & AV_TX_INPLACE),
                                                s->len, (uint64_t)stride));
}

static void vive_tx_pfa(AVTXContext *s, void *dst, void *src, ptrdiff_t stride, int preshuffled)
{
    ViveTxRun run = { s, src, dst };
    AVTXContext *first = &s->sub[0], *second = &s->sub[1];
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_pfa)((uintptr_t)&run, (const uint8_t *)second->map,
                                            second->len * sizeof(*second->map), first->len, second->len,
                                            !!(second->flags & AV_TX_INPLACE), preshuffled,
                                            stride / (ptrdiff_t)sizeof(TXComplex), sizeof(TXComplex), HAVE_BIGENDIAN));
}

#include "tx_plan_adapter.h"
