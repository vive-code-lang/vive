/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavutil/tx_priv.h"

#if ARCH_X86_64 && HAVE_AVX_EXTERNAL && HAVE_FMA3_EXTERNAL
#include <xmmintrin.h>
extern float ff_tx_tab_32_float[];
bool vive_x86_fft_fixed_output(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                               const uint8_t *, size_t);
#define DECL(n, isa) \
    void ff_tx_fft##n##_float_##isa(AVTXContext *, void *, void *, ptrdiff_t); \
    void ff_tx_fft##n##_ns_float_##isa(AVTXContext *, void *, void *, ptrdiff_t)
DECL(16, avx);
DECL(16, fma3);
DECL(32, avx);
DECL(32, fma3);

bool vive_x86_fft16_registers(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
void ff_tx_fixed16_regs_a_avx(uint32_t *);
void ff_tx_fixed16_regs_b_avx(uint32_t *);
void ff_tx_fixed16_regs_a_fma3(uint32_t *);
void ff_tx_fixed16_regs_b_fma3(uint32_t *);

static uint32_t sample(unsigned pattern, unsigned lane, uint32_t x)
{
    const uint32_t edges[] = { 0, 0x80000000, 1, 0x80000003, 0x007fffff, 0x00800001,
        0x3f800001, 0x3effffff, 0xc22fffff, 0x36400001, 0x437fffde, 0xbf7fffff,
        0x7f7fffff, 0xff7fffff };
    const uint32_t singular[] = { 0x7f800000, 0xff800000, 0x7fc01234, 0xffc04321,
        0x7f800033, 0xff800099, 0x7f7fffff, 1, 0x80000000, 0x3f800000 };
    switch (pattern) {
    case 0: return (x & 0x807fffff) | (100 + ((x >> 23) & 31)) << 23;
    case 1: return edges[x % FF_ARRAY_ELEMS(edges)];
    case 2: return singular[x % FF_ARRAY_ELEMS(singular)];
    case 3: return 0x7f800001 | (x & 0x80400000) | lane << 2;
    case 4: return x & 0x80000000;
    case 5: return (x & 0x80000000) | (lane == (x & 15) ? 3 : 0);
    default: return x;
    }
}

static void fill(uint32_t *input, unsigned words, unsigned pattern, unsigned seed)
{
    uint32_t x = seed + 17;
    for (unsigned i = 0; i < words; i++) {
        x = x * 1664525u + 1013904223u;
        input[i] = sample(pattern, i, x);
    }
}

static unsigned mxcsr(unsigned mode, unsigned seed)
{
    static const unsigned sticky[] = { 0, 0, 0, 0, 0x15, 0x2a, 0x3f, 0x04 };
    return 0x1f80 | ((mode & 3) << 13) | ((mode & 4) << 4) |
           ((mode & 8) << 12) | sticky[seed];
}

static int compare(av_tx_fn original, unsigned n, unsigned fused, unsigned gather,
                   unsigned inplace, unsigned mode, unsigned pattern, unsigned seed)
{
    _Alignas(64) uint32_t input[64], work[64], expected[96], actual[96];
    int map[32];
    AVTXContext ctx = { .len = n, .map = map };
    unsigned width = 8 * n;
    fill(input, 2 * n, pattern, seed);
    for (unsigned i = 0; i < n; i++) {
        map[i] = (i * (2 * seed + 1) + 3 * seed) & (n - 1);
        memcpy(work + 2 * i, input + 2 * (gather ? map[i] : i), 8);
    }
    memset(expected, 0xb4, sizeof(expected));
    if (inplace) memcpy(expected + 16, input, width);
    memcpy(actual, expected, sizeof(actual));
    unsigned csr = mxcsr(mode, seed);
    _mm_setcsr(csr);
    original(&ctx, expected + 16, inplace ? expected + 16 : input, 8);
    unsigned want_csr = _mm_getcsr();
    _mm_setcsr(csr);
    if (!vive_x86_fft_fixed_output((uint8_t *)work, width, (uint8_t *)(actual + 16), width,
                                   n, fused, (const uint8_t *)ff_tx_tab_32_float, 36)) return 1;
    unsigned got_csr = _mm_getcsr();
    if (got_csr == want_csr && !memcmp(expected, actual, sizeof(actual))) return 0;
    unsigned i = 0;
    while (i < FF_ARRAY_ELEMS(actual) && actual[i] == expected[i]) i++;
    fprintf(stderr, "n=%u fused=%u gather=%u inplace=%u mode=%u pattern=%u seed=%u "
                    "mxcsr=%04x/%04x lane=%d", n, fused, gather, inplace, mode, pattern,
                    seed, want_csr, got_csr, (int)i - 16);
    if (i < FF_ARRAY_ELEMS(actual)) fprintf(stderr, " expected=%08x actual=%08x", expected[i], actual[i]);
    fputc('\n', stderr);
    return 1;
}

static int compare_registers(unsigned fused, unsigned high, unsigned mode,
                             unsigned pattern, unsigned seed)
{
    void (*original[2][2])(uint32_t *) = {
        { ff_tx_fixed16_regs_b_avx, ff_tx_fixed16_regs_a_avx },
        { ff_tx_fixed16_regs_b_fma3, ff_tx_fixed16_regs_a_fma3 },
    };
    _Alignas(32) uint32_t want[32], got[32];
    fill(want, 32, pattern, seed);
    memcpy(got, want, sizeof(want));
    unsigned csr = mxcsr(mode, seed);
    _mm_setcsr(csr);
    original[fused][high](want);
    unsigned want_csr = _mm_getcsr();
    _mm_setcsr(csr);
    if (!vive_x86_fft16_registers((uint8_t *)got, sizeof(got), 0, fused, high)) return 1;
    if (_mm_getcsr() == want_csr && !memcmp(want, got, sizeof(got))) return 0;
    fprintf(stderr, "FFT16 register group %c fused=%u mode=%u pattern=%u seed=%u differs\n",
            high ? 'A' : 'B', fused, mode, pattern, seed);
    return 1;
}
#endif

int main(void)
{
#if ARCH_X86_64 && HAVE_AVX_EXTERNAL && HAVE_FMA3_EXTERNAL
    unsigned flags = av_get_cpu_flags(), count = 0, old = _mm_getcsr();
    if (!(flags & AV_CPU_FLAG_AVX) || !(flags & AV_CPU_FLAG_FMA3)) return 77;
    ff_tx_init_tabs_float(32);
#define PAIR(n, isa) { ff_tx_fft##n##_ns_float_##isa, ff_tx_fft##n##_float_##isa }
    av_tx_fn original[2][2][2] = {
        { PAIR(16, avx), PAIR(16, fma3) }, { PAIR(32, avx), PAIR(32, fma3) }
    };
    for (unsigned length = 0; length < 2; length++)
        for (unsigned fused = 0; fused < 2; fused++)
            for (unsigned gather = 0; gather < 2; gather++)
                for (unsigned inplace = 0; inplace < 2; inplace++)
                    for (unsigned mode = 0; mode < 16; mode++)
                        for (unsigned pattern = 0; pattern < 7; pattern++)
                            for (unsigned seed = 0; seed < 8; seed++) {
                                if (compare(original[length][fused][gather], 16 << length,
                                            fused, gather, inplace, mode, pattern, seed)) return 1;
                                count++;
                            }
    unsigned placements = 0;
    for (unsigned fused = 0; fused < 2; fused++)
        for (unsigned high = 0; high < 2; high++)
            for (unsigned mode = 0; mode < 16; mode++)
                for (unsigned pattern = 0; pattern < 7; pattern++)
                    for (unsigned seed = 0; seed < 8; seed++) {
                        if (compare_registers(fused, high, mode, pattern, seed)) return 1;
                        placements++;
                    }
    _mm_setcsr(old);
    printf("%u raw FFT16 register banks matched their native 64-point placements\n", placements);
    printf("%u x86 fixed FFT transforms matched output bits, guard bytes and MXCSR\n", count);
    return 0;
#else
    return 77;
#endif
}
