/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TX_MDCT_FFT_ADAPTER_H
#define VIVE_TX_MDCT_FFT_ADAPTER_H
#include "libavutil/avassert.h"
#include "mdct_context.h"

bool vive_tx_mdct_map(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_tx_mdct_double_map(uint8_t *, size_t, uint64_t);
bool VIVE_TX_ROOT(vive_tx_fft_mdct_init)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool VIVE_TX_ROOT(vive_tx_fft_mdct)(const uint8_t *, size_t, const uint8_t *, size_t,
                                    const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                    uint64_t, uint64_t);

bool VIVE_TX_ROOT(vive_tx_mdct_choose)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool VIVE_TX_ROOT(vive_tx_mdct_allocate)(uint64_t, uint64_t, uint64_t, uint64_t *);
bool VIVE_TX_ROOT(vive_tx_mdct_exp)(uint64_t, uint64_t, uint64_t *);
bool VIVE_TX_ROOT(vive_tx_mdct_commit)(uint64_t, uint64_t);
bool VIVE_TX_ROOT(vive_tx_mdct_child)(uint64_t, uint8_t *, size_t);

bool VIVE_TX_ROOT(vive_tx_mdct_choose)(uint64_t frame, uint64_t flags, uint64_t count, uint64_t inverse,
                                      uint64_t direction, uint64_t *code)
{
    ViveMdctSetup *init = (ViveMdctSetup *)(uintptr_t)frame;
    FFTXCodeletOptions opts = {.map_dir = direction};
    *code = (int64_t)ff_tx_init_subtx(init->ctx, TX_TYPE(FFT), flags, &opts, count, inverse, init->scale);
    return true;
}

bool VIVE_TX_ROOT(vive_tx_mdct_allocate)(uint64_t frame, uint64_t count, uint64_t inverse, uint64_t *code)
{
    AVTXContext *s = ((ViveMdctSetup *)(uintptr_t)frame)->ctx;
    s->map = av_malloc_array(count, sizeof(*s->map));
    /* At execution a strided forward output need not contain an aligned
     * contiguous FFT window. Reserve the fallible workspace at initialization. */
    if (!inverse) s->tmp = av_malloc_array(count, sizeof(*s->tmp));
    if (!s->map || (!inverse && !s->tmp)) {
        *code = (int64_t)AVERROR(ENOMEM);
        return true;
    }
    const uint8_t *map = s->sub[0].flags & FF_TX_PRESHUFFLE ? (const uint8_t *)s->sub[0].map : NULL;
    const size_t bytes = count * sizeof(*s->map);
    *code = 0;
    return vive_tx_mdct_map(map, map ? bytes : 0, (uint8_t *)s->map, bytes, HAVE_BIGENDIAN);
}

bool VIVE_TX_ROOT(vive_tx_mdct_exp)(uint64_t frame, uint64_t inverse, uint64_t *code)
{
    AVTXContext *s = ((ViveMdctSetup *)(uintptr_t)frame)->ctx;
    *code = (int64_t)TX_TAB(ff_tx_mdct_gen_exp)(s, inverse ? s->map : NULL);
    return true;
}

bool VIVE_TX_ROOT(vive_tx_mdct_commit)(uint64_t frame, uint64_t count)
{
    AVTXContext *s = ((ViveMdctSetup *)(uintptr_t)frame)->ctx;
    return vive_tx_mdct_double_map((uint8_t *)s->map, count * sizeof(*s->map), HAVE_BIGENDIAN);
}

static int vive_tx_mdct_setup(AVTXContext *s, uint64_t flags, int length, int inverse, const void *scale)
{
    ViveMdctSetup init = {s, scale};
    uint64_t status;
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_mdct_init)((uintptr_t)&init, length, inverse, flags,
                                                  FF_TX_OUT_OF_PLACE, AV_TX_INPLACE, FF_TX_PRESHUFFLE,
                                                  FF_TX_MAP_SCATTER, FF_TX_MAP_GATHER, &status));
    return (int)(int64_t)status;
}

bool VIVE_TX_ROOT(vive_tx_mdct_child)(uint64_t frame, uint8_t *work, size_t bytes)
{
    AVTXContext *s = (AVTXContext *)(uintptr_t)frame;
    s->fn[0](&s->sub[0], work, work, sizeof(TXComplex));
    return true;
}

static void vive_tx_mdct_run(AVTXContext *s, uint8_t *dst, const uint8_t *src, ptrdiff_t stride, int inverse)
{
    const size_t len = s->len, width = sizeof(TXSample), bytes = len * width;
    const ptrdiff_t step = stride;
    const ptrdiff_t last = (ptrdiff_t)(len - 1) * step, low = FFMIN(last, 0);
    const size_t span = (size_t)(FFMAX(last, 0) - low) + width;
    const int separate = !inverse && step != (ptrdiff_t)width;
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_mdct)(inverse ? src + low : src, inverse ? span : 2 * bytes,
              (const uint8_t *)s->map, len / 2 * sizeof(*s->map),
              (const uint8_t *)s->exp, inverse ? 2 * bytes : bytes,
              inverse ? dst : dst + low, inverse ? bytes : span,
              separate ? (uint8_t *)s->tmp : NULL, separate ? bytes : 0,
              (uintptr_t)s, len, inverse, inverse ? -low : 0, inverse ? step : (ptrdiff_t)width,
              inverse ? 0 : -low, inverse ? (ptrdiff_t)width : step, HAVE_BIGENDIAN));
}
#endif
