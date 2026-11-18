/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TX_X86_RADIX_H
#define VIVE_TX_X86_RADIX_H
#include <stdbool.h>
#include "libavutil/avassert.h"

#define VIVE_RADIX_LENGTHS(X) \
    X(64) X(128) X(256) X(512) X(1024) X(2048) X(4096) X(8192) \
    X(16384) X(32768) X(65536) X(131072)
#define VIVE_TABLE_DECL(n) extern float ff_tx_tab_##n##_float[];
extern float ff_tx_tab_32_float[];
VIVE_RADIX_LENGTHS(VIVE_TABLE_DECL)
#undef VIVE_TABLE_DECL

bool vive_tx_fft_x86_radix(const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_tx_fft_x86_radix_synth(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_tx_x86_fft_stage(uint8_t *, size_t, uint64_t, uint64_t);

bool vive_tx_x86_fft_stage(uint8_t *data, size_t bytes, uint64_t n, uint64_t fused)
{
#define VIVE_TABLE_ENTRY(n) ff_tx_tab_##n##_float,
    static const float *const tables[] = { VIVE_RADIX_LENGTHS(VIVE_TABLE_ENTRY) };
#undef VIVE_TABLE_ENTRY
    const float *table = tables[av_log2(n) - 6];
    return vive_tx_fft_x86_radix_synth(data, bytes, (const uint8_t *)table,
                                       (n / 4 + 1) * sizeof(*table), n, fused);
}
#undef VIVE_RADIX_LENGTHS

static void ff_vive_x86_fft_radix(AVTXContext *s, void *out, void *in, bool mapped, bool fused)
{
    size_t bytes = s->len * sizeof(AVComplexFloat);
    av_assert0(vive_tx_fft_x86_radix(out == in ? NULL : in, out == in ? 0 : bytes,
               mapped ? (const uint8_t *)s->map : NULL, mapped ? s->len * sizeof(*s->map) : 0,
               (const uint8_t *)ff_tx_tab_32_float, 9 * sizeof(float), out, bytes, s->len, fused));
}
#endif
