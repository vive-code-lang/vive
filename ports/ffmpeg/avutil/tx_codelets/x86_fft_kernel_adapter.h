/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TX_X86_FFT_KERNEL_H
#define VIVE_TX_X86_FFT_KERNEL_H
#include <stdbool.h>
#include "libavutil/avassert.h"

extern float ff_tx_tab_32_float[];

bool vive_tx_fft_x86_fixed(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

/* A partially overlapping pair of public arrays is one mutable span. The
 * checked butterfly gathers its inputs before touching destination samples. */
static void ff_vive_x86_fft_fixed(AVTXContext *s, void *out, void *in, unsigned count,
                                  bool mapped, bool inverse_four, bool avx, bool fused)
{
    uint8_t work[32 * sizeof(AVComplexFloat)];
    size_t bytes = count * sizeof(AVComplexFloat);
    uintptr_t from = (uintptr_t)in, to = (uintptr_t)out;
    bool overlaps = from <= to ? to - from < bytes : from - to < bytes;
    uintptr_t base = overlaps ? FFMIN(from, to) : to;
    size_t capacity = bytes + (overlaps ? FFMAX(from, to) - base : 0);
    av_assert0(vive_tx_fft_x86_fixed(overlaps ? NULL : in, overlaps ? 0 : bytes,
               mapped ? (const uint8_t *)s->map : NULL, mapped ? count * sizeof(*s->map) : 0,
               count == 32 ? (const uint8_t *)ff_tx_tab_32_float : NULL, count == 32 ? 9 * sizeof(float) : 0,
               (uint8_t *)base, capacity, work, bytes, count, overlaps ? from - base : 0,
               to - base, inverse_four, avx, fused));
}
#endif
