/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TX_MDCT_PFA_ADAPTER_H
#define VIVE_TX_MDCT_PFA_ADAPTER_H
#include "factors.h"

bool vive_tx_mdct_pfa_embed(uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool VIVE_TX_ROOT(vive_tx_fft_mdct_pfa_init)(uint64_t, uint64_t, uint64_t, uint64_t,
                                            uint64_t, uint64_t *);
bool VIVE_TX_ROOT(vive_tx_fft_mdct_pfa)(const uint8_t *, size_t, const uint8_t *, size_t,
       const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
       uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

typedef struct ViveMdctPfaSetup {
    ViveMdctSetup child;
    FFTXCodeletOptions *options;
} ViveMdctPfaSetup;

bool VIVE_TX_ROOT(vive_tx_mdct_pfa_map)(uint64_t, uint64_t, uint64_t, uint64_t *);
bool VIVE_TX_ROOT(vive_tx_mdct_pfa_reserve)(uint64_t, uint64_t, uint64_t *);
bool VIVE_TX_ROOT(vive_tx_mdct_pfa_tables)(uint64_t, uint64_t);

bool VIVE_TX_ROOT(vive_tx_mdct_pfa_map)(uint64_t frame, uint64_t factor, uint64_t inner, uint64_t *code)
{
    ViveMdctPfaSetup *state = (ViveMdctPfaSetup *)(uintptr_t)frame;
    AVTXContext *s = state->child.ctx;
    *code = (int64_t)ff_tx_gen_compound_mapping(s, state->options, s->inv, factor, inner);
    if ((int64_t)*code < 0 || factor != 15) return true;
    int group[15];
    return vive_tx_mdct_pfa_embed((uint8_t *)s->map, (size_t)factor * inner * sizeof(*s->map),
                                  (uint8_t *)group, sizeof(group), HAVE_BIGENDIAN);
}

bool VIVE_TX_ROOT(vive_tx_mdct_pfa_reserve)(uint64_t frame, uint64_t count, uint64_t *code)
{
    AVTXContext *s = ((ViveMdctPfaSetup *)(uintptr_t)frame)->child.ctx;
    s->tmp = av_malloc_array(count, sizeof(*s->tmp));
    *code = s->tmp ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

bool VIVE_TX_ROOT(vive_tx_mdct_pfa_tables)(uint64_t frame, uint64_t factor)
{
    TX_TAB(ff_tx_init_tabs)(factor);
    return true;
}

static int vive_tx_mdct_pfa_setup(AVTXContext *s, const FFTXCodelet *cd, uint64_t flags,
                                  FFTXCodeletOptions *opts, int length, int inverse, const void *scale)
{
    ViveMdctPfaSetup state = { { s, scale }, opts };
    uint64_t code;
    vive_tx_mdct_scale(s, scale);
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_mdct_pfa_init)((uintptr_t)&state, length, inverse,
                                                      flags, cd->factors[0], &code));
    return (int)(int64_t)code;
}

static void vive_tx_mdct_pfa_run(AVTXContext *s, uint8_t *dst, const uint8_t *src,
                                 ptrdiff_t stride, int factor, int inverse)
{
    const size_t n = s->len, w = sizeof(TXSample), bytes = n * w;
    const ptrdiff_t step = stride;
    const ptrdiff_t last = (ptrdiff_t)(n - 1) * step, low = FFMIN(last, 0);
    const size_t span = (size_t)(FFMAX(last, 0) - low) + w;
    const TXSample *table = factor == 7 ? TX_TAB(ff_tx_tab_7) :
                            factor == 9 ? TX_TAB(ff_tx_tab_9) : TX_TAB(ff_tx_tab_53);
    size_t table_bytes = w * (factor == 7 ? 6 : factor == 9 ? 8 : 12);
    TXComplex row[15], scratch[15];
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_mdct_pfa)(
        inverse ? src + low : src, inverse ? span : 2 * bytes,
        (const uint8_t *)s->map, n * sizeof(*s->map), (const uint8_t *)s->exp,
        inverse ? 2 * bytes : bytes, (const uint8_t *)s->sub->map, s->sub->len * sizeof(*s->map),
        (const uint8_t *)table, table_bytes, inverse ? dst : dst + low, inverse ? bytes : span,
        (uint8_t *)s->tmp, bytes, (uint8_t *)row, factor * sizeof(*row),
        (uint8_t *)scratch, factor == 15 ? sizeof(scratch) : 0, (uintptr_t)s, n, factor, inverse,
        inverse ? -low : 0, inverse ? step : (ptrdiff_t)w, inverse ? 0 : -low,
        inverse ? (ptrdiff_t)w : step, HAVE_BIGENDIAN, !inverse && ff_vive_fft7_signed_product()));
}
#endif
