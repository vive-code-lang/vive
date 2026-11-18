/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TX_FULL_IMDCT_ADAPTER_H
#define VIVE_TX_FULL_IMDCT_ADAPTER_H
#include "libavutil/cpu.h"

bool vive_tx_imdct_stage(uint8_t *, size_t);
bool VIVE_TX_ROOT(vive_tx_imdct_full)(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);

static inline void vive_tx_full_inverse(AVTXContext *s, void *output, void *input, ptrdiff_t stride)
{
    TXSample *dst = output;
    TXSample *center = dst + s->len / 2;
    const size_t bytes = 2 * (size_t)s->len * sizeof(*dst);
    const bool stage = (s->flags & FF_TX_ALIGNED) && (uintptr_t)center % av_cpu_max_align();
    if (stage)
        av_assert0(vive_tx_imdct_stage((uint8_t *)dst, bytes));
    s->fn[0](&s->sub[0], stage ? dst : center, input, stride);
    av_assert0(VIVE_TX_ROOT(vive_tx_imdct_full)((uint8_t *)dst, bytes, s->len, stage, HAVE_BIGENDIAN));
}
#endif
