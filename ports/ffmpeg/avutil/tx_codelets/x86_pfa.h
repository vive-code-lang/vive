/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TX_X86_PFA_H
#define VIVE_TX_X86_PFA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "libavutil/avassert.h"
bool vive_tx_x86_fft15(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                       uint8_t *, size_t, uint8_t *, size_t, uint64_t source0, uint64_t block,
                       uint64_t output0, uint64_t stride, uint64_t shuffled);
bool vive_tx_x86_pfa15(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                       const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t context, uint64_t columns, uint64_t shuffled);
bool vive_tx_x86_pfa15_scatter(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t length, uint64_t output0, uint64_t stride);
bool vive_tx_x86_pfa15_map(uint8_t *, size_t, uint8_t *, size_t, uint64_t blocks, uint64_t embed);
bool vive_tx_x86_pfa15_init(uint64_t context, uint64_t length, uint64_t factor, uint64_t flags,
                            uint64_t inverse, uint64_t out_of_place, uint64_t required,
                            uint64_t compound, uint64_t *status);
bool ff_vive_tx_x86_pfa_child(uint64_t, uint8_t *, size_t);
bool ff_vive_tx_x86_pfa_tables(uint64_t, uint64_t);
bool ff_vive_tx_x86_pfa_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tx_x86_pfa_map(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tx_x86_pfa_choose(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
extern float ff_tx_tab_53_float[];
void ff_tx_call_fft_float_avx2(AVTXContext *, void *, av_tx_fn);
void ff_vive_tx_x86_fft15(AVTXContext *, void *, void *, ptrdiff_t);
void ff_vive_tx_x86_fft15_ns(AVTXContext *, void *, void *, ptrdiff_t);
void ff_vive_tx_x86_pfa15(AVTXContext *, void *, void *, ptrdiff_t);
void ff_vive_tx_x86_pfa15_ns(AVTXContext *, void *, void *, ptrdiff_t);

typedef struct VivePfaInit {
    AVTXContext *ctx;
    FFTXCodeletOptions *options;
    const void *scale;
} VivePfaInit;

bool ff_vive_tx_x86_pfa_tables(uint64_t frame, uint64_t length)
{
    ff_tx_init_tabs_float((int)length);
    return true;
}
bool ff_vive_tx_x86_pfa_allocate(uint64_t raw, uint64_t length, uint64_t *status)
{
    AVTXContext *s = ((VivePfaInit *)(uintptr_t)raw)->ctx;
    s->tmp = av_malloc_array(length, sizeof(AVComplexFloat));
    *status = s->tmp ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}
bool ff_vive_tx_x86_pfa_choose(uint64_t raw, uint64_t flags, uint64_t length,
                               uint64_t inverse, uint64_t *status)
{
    VivePfaInit *frame = (void *)(uintptr_t)raw;
    FFTXCodeletOptions sub = { .map_dir = FF_TX_MAP_SCATTER };
    *status = (int64_t)ff_tx_init_subtx(frame->ctx, AV_TX_FLOAT_FFT, flags,
                                        &sub, (int)length, (int)inverse, frame->scale);
    return true;
}
bool ff_vive_tx_x86_pfa_map(uint64_t raw, uint64_t columns, uint64_t factor,
                            uint64_t inverse, uint64_t compound, uint64_t *status)
{
    VivePfaInit *frame = (void *)(uintptr_t)raw;
    AVTXContext *s = frame->ctx;
    FFTXCodeletOptions gather = { .map_dir = FF_TX_MAP_GATHER };
    int rc = compound ? ff_tx_gen_compound_mapping(s, frame->options, s->inv, (int)factor, (int)columns) :
                        ff_tx_gen_pfa_input_map(s, &gather, 3, 5);
    *status = (int64_t)rc;
    if (rc < 0) return true;
    int stage[15];
    return vive_tx_x86_pfa15_map((uint8_t *)s->map, columns * 15 * sizeof(*s->map),
                                 (uint8_t *)stage, sizeof(stage), columns, compound);
}
static int ff_vive_tx_x86_setup(AVTXContext *s, FFTXCodeletOptions *opts, const void *scale,
                                unsigned length, unsigned inverse, uint64_t flags, unsigned compound)
{
    VivePfaInit frame = {s, opts, scale};
    uint64_t status;
    av_assert0(vive_tx_x86_pfa15_init((uintptr_t)&frame, length, 15, flags, inverse,
               FF_TX_OUT_OF_PLACE, AV_TX_INPLACE | FF_TX_PRESHUFFLE | FF_TX_ASM_CALL, compound, &status));
    return (int)(int64_t)status;
}
static int ff_vive_tx_x86_factor15_init(AVTXContext *s, const FFTXCodelet *cd, uint64_t flags,
                                        FFTXCodeletOptions *opts, int len, int inv, const void *scale)
{
    return ff_vive_tx_x86_setup(s, opts, scale, len, inv, flags, 0);
}
static int ff_vive_tx_x86_pfa15_init(AVTXContext *s, const FFTXCodelet *cd, uint64_t flags,
                                     FFTXCodeletOptions *opts, int len, int inv, const void *scale)
{
    return ff_vive_tx_x86_setup(s, opts, scale, len, inv, flags, 1);
}
bool ff_vive_tx_x86_pfa_child(uint64_t raw, uint8_t *data, size_t size)
{
    AVTXContext *s = (void *)(uintptr_t)raw;
    ff_tx_call_fft_float_avx2(s->sub, data, s->fn[0]);
    return true;
}
static void ff_vive_tx_x86_factor(AVTXContext *s, void *out, void *in, ptrdiff_t stride, int ordered)
{
    const uintptr_t src = (uintptr_t)in, dst = (uintptr_t)out;
    const ptrdiff_t last = 14 * stride;
    uintptr_t lo = dst + FFMIN(last, 0), hi = dst + FFMAX(last, 0) + sizeof(AVComplexFloat);
    const size_t bytes = 15 * sizeof(AVComplexFloat);
    int overlap = src < hi && lo < src + bytes;
    if (overlap) { lo = FFMIN(src, lo); hi = FFMAX(hi, src + bytes); }
    AVComplexFloat stage[15];
    av_assert0(vive_tx_x86_fft15(overlap ? NULL : in, overlap ? 0 : bytes,
               (const uint8_t *)s->map, 15 * sizeof(*s->map), (const uint8_t *)ff_tx_tab_53_float,
               12 * sizeof(float), (uint8_t *)lo, hi - lo, (uint8_t *)stage, sizeof(stage),
               overlap ? src - lo : 0, 0, dst - lo, stride, ordered));
}
static void ff_vive_tx_x86_compound(AVTXContext *s, void *out, void *in, ptrdiff_t stride, int ordered)
{
    const size_t bytes = s->len * sizeof(AVComplexFloat), count = s->sub->len;
    const uint8_t *maps = (void *)s->map;
    size_t map_bytes = 2 * s->len * sizeof(*s->map);
    AVComplexFloat stage[15];
    av_assert0(vive_tx_x86_pfa15(in, bytes, maps, map_bytes, (const uint8_t *)s->sub->map,
               count * sizeof(*s->sub->map), (const uint8_t *)ff_tx_tab_53_float, 12 * sizeof(float),
               (uint8_t *)s->tmp, bytes, (uint8_t *)stage, sizeof(stage), (uintptr_t)s, count, ordered));
    ptrdiff_t last = ((ptrdiff_t)s->len - 1) * stride;
    ptrdiff_t low = FFMIN(0, last), high = FFMAX(0, last);
    av_assert0(vive_tx_x86_pfa15_scatter((uint8_t *)s->tmp, bytes, maps, map_bytes,
               (uint8_t *)out + low, high - low + sizeof(AVComplexFloat), s->len, -low, stride));
}
void ff_vive_tx_x86_fft15(AVTXContext *s, void *out, void *in, ptrdiff_t stride)
{
    ff_vive_tx_x86_factor(s, out, in, stride, 0);
}
void ff_vive_tx_x86_fft15_ns(AVTXContext *s, void *out, void *in, ptrdiff_t stride)
{
    ff_vive_tx_x86_factor(s, out, in, stride, 1);
}
void ff_vive_tx_x86_pfa15(AVTXContext *s, void *out, void *in, ptrdiff_t stride)
{
    ff_vive_tx_x86_compound(s, out, in, stride, 0);
}
void ff_vive_tx_x86_pfa15_ns(AVTXContext *s, void *out, void *in, ptrdiff_t stride)
{
    ff_vive_tx_x86_compound(s, out, in, stride, 1);
}
#endif
