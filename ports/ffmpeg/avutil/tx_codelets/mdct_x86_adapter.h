/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TX_MDCT_X86_ADAPTER_H
#define VIVE_TX_MDCT_X86_ADAPTER_H
#include "mdct_context.h"
#define VIVE_TX_ROOT(name) name ## _f32
#include "mdct_scale.h"
#undef VIVE_TX_ROOT

bool vive_tx_fft_mdct_fused_map(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_tx_fft_mdct_fused_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                  uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_tx_fft_mdct_fused(const uint8_t *, size_t, const uint8_t *, size_t,
                             const uint8_t *, size_t, uint8_t *, size_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_tx_mdct_fused_reserve(uint64_t, uint64_t, uint64_t *);
bool vive_tx_mdct_fused_child(uint64_t, uint8_t *, size_t);
void ff_tx_call_fft_float_avx2(AVTXContext *, void *, av_tx_fn);

bool vive_tx_mdct_fused_reserve(uint64_t frame, uint64_t half, uint64_t *status)
{
    AVTXContext *s = ((ViveMdctSetup *)(uintptr_t)frame)->ctx;
    const size_t bytes = half * sizeof(*s->map);
    s->map = av_malloc_array(2 * half, sizeof(*s->map));
    if (!s->map) {
        *status = (int64_t)AVERROR(ENOMEM);
        return true;
    }
    *status = 0;
    return vive_tx_fft_mdct_fused_map((const uint8_t *)s->sub->map, bytes,
                                      (uint8_t *)s->map, 2 * bytes, HAVE_BIGENDIAN);
}

static int vive_tx_mdct_fused_setup(AVTXContext *s, uint64_t flags, int length, const void *scale)
{
    ViveMdctSetup state = {s, scale};
    uint64_t status;
    vive_tx_mdct_scale(s, scale);
    av_assert0(vive_tx_fft_mdct_fused_init((uintptr_t)&state, length, flags, FF_TX_OUT_OF_PLACE,
                AV_TX_INPLACE, FF_TX_PRESHUFFLE, FF_TX_ASM_CALL, FF_TX_MAP_GATHER, &status));
    return (int)(int64_t)status;
}

bool vive_tx_mdct_fused_child(uint64_t frame, uint8_t *data, size_t bytes)
{
    AVTXContext *s = (AVTXContext *)(uintptr_t)frame;
    ff_tx_call_fft_float_avx2(s->sub, data, s->fn[0]);
    return true;
}

void ff_tx_mdct_inv_float_avx2(AVTXContext *s, void *output, void *input, ptrdiff_t stride)
{
    const size_t bytes = (size_t)s->len * sizeof(TXSample);
    const ptrdiff_t last = (s->len - 1) * stride;
    const ptrdiff_t low = FFMIN(0, last), high = FFMAX(0, last);
    av_assert0(vive_tx_fft_mdct_fused((const uint8_t *)input + low, high - low + sizeof(TXSample),
               (const uint8_t *)s->map, s->len * sizeof(*s->map), (const uint8_t *)s->exp, 2 * bytes,
               output, bytes, (uintptr_t)s, s->len, -low, stride, HAVE_BIGENDIAN));
}
#endif
