/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TX_X86_FFT_ENTRIES_H
#define VIVE_TX_X86_FFT_ENTRIES_H
#include "x86_fft_kernel_adapter.h"

typedef struct ViveX86FftSetup {
    AVTXContext *ctx;
    FFTXCodeletOptions *opts;
} ViveX86FftSetup;

bool vive_tx_fft_x86_setup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_tx_x86_fft_tables(uint64_t);
bool vive_tx_x86_fft_reverse(uint64_t, uint64_t *);
bool vive_tx_x86_fft_parity(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool vive_tx_x86_fft_tables(uint64_t length)
{
    ff_tx_init_tabs_float(length);
    return true;
}

bool vive_tx_x86_fft_reverse(uint64_t frame, uint64_t *code)
{
    ViveX86FftSetup *state = (ViveX86FftSetup *)(uintptr_t)frame;
    *code = (int64_t)ff_tx_gen_ptwo_revtab(state->ctx, state->opts);
    return true;
}

bool vive_tx_x86_fft_parity(uint64_t frame, uint64_t length, uint64_t inverse,
                            uint64_t basis, uint64_t interleave, uint64_t *code)
{
    ViveX86FftSetup *state = (ViveX86FftSetup *)(uintptr_t)frame;
    *code = (int64_t)ff_tx_gen_split_radix_parity_revtab(state->ctx, length, inverse,
                                                        state->opts, basis, interleave);
    return true;
}

static int vive_x86_fft_setup(AVTXContext *s, const FFTXCodelet *cd, FFTXCodeletOptions *opts,
                              int length, int inverse, int basis, int interleave)
{
    ViveX86FftSetup state = {s, opts};
    uint64_t status;
    av_assert0(vive_tx_fft_x86_setup((uintptr_t)&state, length, inverse, cd->max_len,
                                     basis, interleave, &status));
    return (int)(int64_t)status;
}

#define VIVE_X86_FIXED(name, cpu, n, mapped, inverse_four, avx, fused)          \
void TX_FN_NAME(name, cpu)(AVTXContext *ctx, void *out, void *in, ptrdiff_t st) \
{                                                                              \
    ff_vive_x86_fft_fixed(ctx, out, in, n, mapped, inverse_four, avx, fused);    \
}

VIVE_X86_FIXED(fft2,     sse3, 2, 0, 0, 0, 0)
VIVE_X86_FIXED(fft4_fwd, sse2, 4, 0, 0, 0, 0)
VIVE_X86_FIXED(fft4_inv, sse2, 4, 0, 1, 0, 0)
VIVE_X86_FIXED(fft8,     sse3, 8, 1, 0, 0, 0)
VIVE_X86_FIXED(fft8_ns,  sse3, 8, 0, 0, 0, 0)
VIVE_X86_FIXED(fft8,      avx, 8, 1, 0, 1, 0)
VIVE_X86_FIXED(fft8_ns,   avx, 8, 0, 0, 1, 0)
VIVE_X86_FIXED(fft16,     avx, 16, 1, 0, 1, 0)
VIVE_X86_FIXED(fft16_ns,  avx, 16, 0, 0, 1, 0)
VIVE_X86_FIXED(fft16,    fma3, 16, 1, 0, 1, 1)
VIVE_X86_FIXED(fft16_ns, fma3, 16, 0, 0, 1, 1)
#if ARCH_X86_64
#include "x86_radix_adapter.h"

VIVE_X86_FIXED(fft32,     avx, 32, 1, 0, 1, 0)
VIVE_X86_FIXED(fft32_ns,  avx, 32, 0, 0, 1, 0)
VIVE_X86_FIXED(fft32,    fma3, 32, 1, 0, 1, 1)
VIVE_X86_FIXED(fft32_ns, fma3, 32, 0, 0, 1, 1)

#define VIVE_X86_RADIX(name, cpu, mapped, fused)                                \
void TX_FN_NAME(name, cpu)(AVTXContext *ctx, void *out, void *in, ptrdiff_t st) \
{                                                                               \
    ff_vive_x86_fft_radix(ctx, out, in, mapped, fused);                          \
}
VIVE_X86_RADIX(fft_sr,      avx,  1, 0)
VIVE_X86_RADIX(fft_sr_ns,   avx,  0, 0)
VIVE_X86_RADIX(fft_sr,     fma3,  1, 1)
VIVE_X86_RADIX(fft_sr_ns,  fma3,  0, 1)
VIVE_X86_RADIX(fft_sr,     avx2,  1, 1)
VIVE_X86_RADIX(fft_sr_ns,  avx2,  0, 1)
#undef VIVE_X86_RADIX
#endif
#undef VIVE_X86_FIXED
#endif
