/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include "libavutil/tx_priv.h"

#if ARCH_X86_64 && HAVE_AVX_EXTERNAL && HAVE_FMA3_EXTERNAL && HAVE_AVX2_EXTERNAL
#include <xmmintrin.h>
#include "x86_radix_adapter.h"
#define DECLARE(isa) \
    void ff_tx_fft_sr_float_##isa(AVTXContext *, void *, void *, ptrdiff_t); \
    void ff_tx_fft_sr_ns_float_##isa(AVTXContext *, void *, void *, ptrdiff_t)
DECLARE(avx); DECLARE(fma3); DECLARE(avx2);
#define PAIR(isa) { ff_tx_fft_sr_ns_float_##isa, ff_tx_fft_sr_float_##isa }
static av_tx_fn const original[][2] = { PAIR(avx), PAIR(fma3), PAIR(avx2) };

static uint32_t sample(unsigned pattern, unsigned lane, uint32_t x)
{
    static const uint32_t edge[] = { 0, 0x80000000, 1, 0x80000003, 0x007fffff, 0x00800001,
        0x3f800001, 0x3effffff, 0xc22fffff, 0x36400001, 0x437fffde, 0xbf7fffff,
        0x7f7fffff, 0xff7fffff };
    static const uint32_t singular[] = { 0x7f800000, 0xff800000, 0x7fc01234, 0xffc04321,
        0x7f800033, 0xff800099, 0x7f7fffff, 1, 0x80000000, 0x3f800000 };
    switch (pattern) {
    case 0: return (x & 0x807fffff) | (100 + ((x >> 23) & 31)) << 23;
    case 1: return edge[x % FF_ARRAY_ELEMS(edge)];
    case 2: return singular[x % FF_ARRAY_ELEMS(singular)];
    case 3: return 0x7f800001 | (x & 0x80400000) | lane << 2;
    case 4: return x & 0x80000000;
    case 5: return (x & 0x80000000) | (lane % 19 == 0 ? 3 : 0);
    default: return x;
    }
}

static int compare(AVTXContext *s, unsigned isa, unsigned arrangement, unsigned mode,
                   unsigned pattern, unsigned seed)
{
    unsigned n = s->len, width = n * 8, guarded = width + 128;
    uint32_t *input = av_malloc(width), *wanted = av_malloc(guarded), *got = av_malloc(guarded);
    unsigned inplace = arrangement == 2, mapped = arrangement == 1, x = seed + 17;
    for (unsigned i = 0; i < 2*n; i++) {
        x = 1664525u*x + 1013904223u;
        input[i] = sample(pattern, i, x);
    }
    memset(wanted, 0xb4, guarded);
    if (inplace)
        memcpy(wanted + 16, input, width);
    memcpy(got, wanted, guarded);
    unsigned original_csr = _mm_getcsr();
    unsigned csr = 0x1f80 | ((mode & 3) << 13) | ((mode & 4) << 4) |
                   ((mode & 8) << 12) | (seed & 0x3f);
    _mm_setcsr(csr);
    original[isa][mapped](s, wanted + 16, inplace ? wanted + 16 : input, 8);
    unsigned expected_flags = _mm_getcsr();
    _mm_setcsr(csr);
    ff_vive_x86_fft_radix(s, got + 16, inplace ? got + 16 : input, mapped, isa != 0);
    unsigned got_flags = _mm_getcsr();
    _mm_setcsr(original_csr);
    int fail = expected_flags != got_flags || memcmp(wanted, got, guarded);
    if (fail) {
        unsigned i = 0;
        while (i < guarded/4 && wanted[i] == got[i]) i++;
        fprintf(stderr, "n=%u inverse=%d isa=%u arrangement=%u mode=%u pattern=%u seed=%u "
                "MXCSR=%04x/%04x lane=%d", n, s->inv, isa, arrangement, mode, pattern, seed,
                expected_flags, got_flags, (int)i - 16);
        if (i < guarded/4) fprintf(stderr, " wanted=%08x got=%08x", wanted[i], got[i]);
        fputc('\n', stderr);
    }
    av_free(wanted); av_free(got); av_free(input);
    return fail;
}
#endif

int main(void)
{
#if ARCH_X86_64 && HAVE_AVX_EXTERNAL && HAVE_FMA3_EXTERNAL && HAVE_AVX2_EXTERNAL
    const int features = AV_CPU_FLAG_AVX | AV_CPU_FLAG_FMA3 | AV_CPU_FLAG_AVX2;
    const int rounding[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    unsigned count = 0, old = _mm_getcsr();
    int old_round = fegetround();
    if ((av_get_cpu_flags() & features) != features) return 77;
    for (unsigned n = 32, level = 0; n <= 131072; n *= 2, level++) {
        fesetround(rounding[level % 4]);
        ff_tx_init_tabs_float(n);
    }
    fesetround(old_round);
    _mm_setcsr(old);
    if (ff_tx_tab_32_float[1] == ff_tx_tab_64_float[2]) return 2;
    for (unsigned n = 64, level = 0; n <= 131072; n *= 2, level++) {
        for (unsigned inverse = 0; inverse < 2; inverse++) {
            AVTXContext ctx = { .len = n, .inv = inverse };
            FFTXCodeletOptions opts = { .map_dir = FF_TX_MAP_GATHER };
            if (ff_tx_gen_split_radix_parity_revtab(&ctx, n, inverse, &opts, 8, 2) < 0) return 3;
            for (unsigned isa = 0; isa < 3; isa++)
                for (unsigned arrangement = 0; arrangement < 3; arrangement++) {
                    unsigned rounds = n <= 256 ? 16 * 7 : 7;
                    for (unsigned i = 0; i < rounds; i++) {
                        unsigned mode = n <= 256 ? i/7 : (level + i + isa + inverse + arrangement) % 16;
                        unsigned pattern = i % 7;
                        unsigned seed = ((i + isa + inverse) % 3) * (level + 1);
                        if (compare(&ctx, isa, arrangement, mode, pattern, seed)) return 1;
                        count++;
                    }
                }
            av_free(ctx.map);
        }
        printf("%u-point x86 split-radix passed, %u cumulative transforms\n", n, count);
        fflush(stdout);
    }
    return 0;
#else
    return 77;
#endif
}
