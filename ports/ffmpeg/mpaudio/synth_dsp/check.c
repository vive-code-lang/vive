/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Compare this driver's observations from independently linked FFmpeg builds. */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../float/fenv/controls.h"
#include "libavcodec/mpegaudiodsp.h"
#include "libavutil/cpu.h"
#include "libavutil/md5.h"

static unsigned random_word(uint32_t *seed)
{
    *seed = *seed * 1664525u + 1013904223u;
    return *seed;
}

static uint32_t float_word(uint32_t *seed, unsigned shape, unsigned i)
{
    unsigned word = random_word(seed);
    switch (shape) {
    case 0: return word & 0x80000000u;
    case 1: return word & 0x807fffffu;
    case 2: return (word & 0x807fffffu) | ((1 + word % 3) << 23);
    case 3: return (word & 0x807fffffu) | ((250 + word % 5) << 23);
    case 4: return i % 47 == 0 ? 0x7f800000u : 0;
    case 5: return i % 47 == 0 ? 0xff80137au : 0;
    case 6: return i % 47 == 0 ? 0x7fc0137au : 0;
    case 9: return (word & 0x807fffffu) | 0x7f800001u;
    case 10:
        if (i % 3 == 0)
            return (word & 0x807fffffu) | 0x7f800001u;
        break;
    }
    return (word & 0x807fffffu) | ((62 + word % 123) << 23);
}

typedef struct State {
    _Alignas(32) uint32_t ring[1024], bands[32], window[768], out[256];
    int offset, dither;
} State;

static struct {
    void *slot, *band, *win, *output;
    int *dither;
    ptrdiff_t stride;
    unsigned calls;
} callback;

#define CUSTOM(name, word, sample) \
static void dct_##name(word *out, const word *band) \
{ \
    assert(out == callback.slot && band == callback.band); \
    memcpy(out, band, 32 * sizeof(*out)); \
    callback.calls = callback.calls * 10 + 1; \
} \
static void window_##name(word *history, word *window, int *dither, sample *out, ptrdiff_t stride) \
{ \
    assert(history == callback.slot && window == callback.win && dither == callback.dither); \
    assert(out == callback.output && stride == callback.stride); \
    callback.calls = callback.calls * 10 + 2; \
    for (int i = 0; i < 32; i++) \
        memcpy(out + i * stride, history + 31 - i, sizeof(*out)); \
    *dither = 721 + callback.calls; \
}
CUSTOM(fixed, int32_t, int16_t)
CUSTOM(floating, float, float)

static void report(const void *data, size_t size)
{
    unsigned char digest[16];
    av_md5_sum(digest, data, size);
    for (size_t i = 0; i < sizeof(digest); i++)
        printf("%02x", digest[i]);
}

/* The source writes each sample directly. Valid float output can refer to
 * still-live history or coefficients. The caller can also use the wrap copy
 * as a custom coefficient table. */
static void overlapping_windows(MPADSPContext *dsp, unsigned profile)
{
    unsigned layouts = dsp->apply_window_float == ff_mpadsp_apply_window_float ? 4 : 5;
    for (unsigned layout = 0; layout < layouts; layout++) {
        State s;
        uint32_t seed = 417;
        float *ring = (float *)s.ring, *win = (float *)s.window;
        for (unsigned i = 0; i < 1024; i++)
            ring[i] = (int32_t)random_word(&seed) * 0x1p-31f;
        for (unsigned i = 0; i < 768; i++)
            win[i] = (int32_t)random_word(&seed) * 0x1p-31f;
        for (unsigned i = 0; i < 32; i++)
            ((float *)s.bands)[i] = (int32_t)random_word(&seed) * 0x1p-31f;
        s.offset = 192;
        s.dither = 3;
        /* The last table fits in this ring and intersects its wrap copy. */
        if (layout == 3)
            win = ring + 256;
        float *pcm = layout == 1 ? ring + s.offset + 32 :
                     layout == 2 ? win + 36 : (float *)s.out;
        /* SIMD ignores dither and admits a null pointer here. */
        ff_mpa_synth_filter_float(dsp, ring, &s.offset, win, layout == 4 ? NULL : &s.dither,
                                  pcm, 1, (float *)s.bands);
        printf("overlap %u %u ", profile, layout);
        report(pcm, 32 * sizeof(float));
        putchar('\n');
    }
}

#if defined(__aarch64__)
static unsigned saturation(void)
{
    uint64_t status;
    __asm__ volatile ("mrs %0, fpsr" : "=r"(status));
    return (unsigned)(status >> 27) & 1u;
}

static void set_saturation(unsigned flag)
{
    uint64_t status;
    __asm__ volatile ("mrs %0, fpsr" : "=r"(status));
    status = (status & ~(UINT64_C(1) << 27)) | ((uint64_t)flag << 27);
    __asm__ volatile ("msr fpsr, %0" : : "r"(status) : "memory");
}

/* The vector callback narrows two unused lanes. These custom tables make
 * just one of those lanes saturate, with zero PCM and zero final dither. */
static void unused_fixed_lanes(MPADSPContext *dsp, unsigned profile)
{
    for (int lane = 0; lane < 2; lane++) {
        _Alignas(32) int32_t ring[1024] = {0}, win[768] = {0}, bands[32] = {0};
        _Alignas(32) int16_t pcm[32];
        int offset = 0, dither = 0;
        if (lane == 0) {
            ring[496] = 1 << 25;
            win[512] = 1 << 16;
        } else {
            ring[33] = ring[95] = 1 << 25;
            win[49] = 1 << 16;
            win[81] = -(1 << 16);
        }
        set_saturation(0);
        ff_mpa_synth_filter_fixed(dsp, ring, &offset, win, &dither, pcm, 1, bands);
        printf("unused %u %d %u %d ", profile, lane, saturation(), dither);
        report(pcm, sizeof(pcm));
        putchar('\n');
    }
}
#endif

static void exercise(MPADSPContext dsp, unsigned cpu, unsigned mode, unsigned denormal,
                     unsigned floating, unsigned custom, unsigned shape, int stride, unsigned index)
{
    State s;
    uint32_t seed = 137u + shape;
    for (unsigned i = 0; i < 1024; i++)
        s.ring[i] = floating ? float_word(&seed, shape < 9 ? (shape + 1) % 9 : shape, i) : random_word(&seed);
    for (unsigned i = 0; i < 32; i++)
        s.bands[i] = floating ? float_word(&seed, shape, i) : random_word(&seed);
    for (unsigned i = 0; i < 768; i++) {
        /* Includes caller-specific SIMD packing and large signed coefficients. */
        if (floating && shape >= 9)
            s.window[i] = float_word(&seed, shape, i);
        else if (floating && (shape & 1))
            s.window[i] = float_word(&seed, 8, i);
        else if (floating)
            memcpy(s.window + i, ff_mpa_synth_window_float + i, sizeof(float));
        else
            s.window[i] = random_word(&seed);
    }
    memset(s.out, 0xa5, sizeof(s.out));
    s.offset = ((custom + index + shape) % 16) * 32;
    s.dither = (shape & 1) ? -33554433 : 33554433;
    callback.slot = s.ring + s.offset;
    callback.band = s.bands;
    callback.win = s.window;
    callback.output = s.out + 96;
    callback.stride = stride;
    callback.dither = &s.dither;
    callback.calls = 0;
    if (custom & 1) {
        dsp.dct32_float = dct_floating;
        dsp.dct32_fixed = dct_fixed;
    }
    if (custom & 2) {
        dsp.apply_window_float = window_floating;
        dsp.apply_window_fixed = window_fixed;
    }

    mpa_test_clear();
#if defined(__aarch64__)
    set_saturation(shape == 8);
#endif
    if (floating)
        ff_mpa_synth_filter_float(&dsp, (float *)s.ring, &s.offset, (float *)s.window,
                                  &s.dither, callback.output, stride, (float *)s.bands);
    else
        ff_mpa_synth_filter_fixed(&dsp, (int32_t *)s.ring, &s.offset, (int32_t *)s.window,
                                  &s.dither, callback.output, stride, (int32_t *)s.bands);
    unsigned status = mpa_test_status();
#if defined(__aarch64__)
    status |= saturation() << 27;
#endif
    printf("%u %u %u %u %u %u %d %u %d %d %u %x ", cpu, mode, denormal, floating,
           custom, shape, stride, index, s.offset, s.dither, callback.calls, status);
    report(s.ring, sizeof(s.ring));
    putchar(' ');
    report(s.out, sizeof(s.out));
    putchar('\n');
}

int main(void)
{
    int cpu = av_get_cpu_flags();
    int flags[] = {0,
#if defined(__x86_64__)
        cpu & (AV_CPU_FLAG_MMX | AV_CPU_FLAG_MMXEXT | AV_CPU_FLAG_SSE | AV_CPU_FLAG_SSE2),
#endif
        cpu};
    int strides[] = {-3, 0, 1, 2, 3};
#if defined(__aarch64__)
    const unsigned environments = 16;  /* FZ, FIZ, DN, AH */
#else
    const unsigned environments = 4;   /* FTZ, DAZ */
#endif
    ff_mpa_synth_init_fixed();
    ff_mpa_synth_init_float();
    for (unsigned dispatch = 0; dispatch < sizeof(flags) / sizeof(flags[0]); dispatch++) {
        MPADSPContext dsp;
        av_force_cpu_flags(flags[dispatch]);
        ff_mpadsp_init(&dsp);
        mpa_test_controls(0, 0);
        overlapping_windows(&dsp, dispatch);
#if defined(__aarch64__)
        unused_fixed_lanes(&dsp, dispatch);
#endif
        for (unsigned mode = 0; mode < 4; mode++)
            for (unsigned denormal = 0; denormal < environments; denormal++) {
                mpa_test_controls(mode, denormal);
                for (unsigned floating = 0; floating < 2; floating++)
                    for (unsigned custom = 0; custom < 4; custom++)
                        for (unsigned shape = 0; shape < 11; shape++)
                            for (unsigned j = 0; j < sizeof(strides) / sizeof(strides[0]); j++)
                                exercise(dsp, dispatch, mode, denormal, floating, custom,
                                         shape, strides[j], j);
            }
    }
    fesetenv(FE_DFL_ENV);
    av_force_cpu_flags(-1);
    return 0;
}
