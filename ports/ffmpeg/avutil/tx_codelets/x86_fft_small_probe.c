/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include <xmmintrin.h>
#define TX_FLOAT
#include "libavutil/tx_priv.h"
#include "libavutil/mem.h"
#include "x86_fft_kernel_adapter.h"
TX_DECL_FN(fft2, sse3)
TX_DECL_FN(fft4_fwd, sse2)
TX_DECL_FN(fft4_inv, sse2)
TX_DECL_FN(fft8, sse3)
TX_DECL_FN(fft8_ns, sse3)
TX_DECL_FN(fft8, avx)
TX_DECL_FN(fft8_ns, avx)

static uint32_t sample(unsigned seed, unsigned pattern)
{
    static const uint32_t edges[] = {0, 0x80000000, 1, 0x80000009, 0x007fffff,
        0x00800001, 0x3f800001, 0xbf7fffed, 0x7f7fffff, 0xff7fffff};
    static const uint32_t specials[] = {0x7f800000, 0xff800000, 0x7fc12344, 0xffc98765,
        0x7f8a0001, 0xff800123, 0x3f800000, 0x00000001, 0, 0x80000000};
    if (pattern == 1) return edges[seed % FF_ARRAY_ELEMS(edges)];
    if (pattern == 2) return specials[seed % FF_ARRAY_ELEMS(specials)];
    float value = (float)((double)(int32_t)seed / 0x1p17);
    uint32_t raw;
    memcpy(&raw, &value, 4);
    return raw;
}

int main(void)
{
    static const struct Kernel { av_tx_fn run; unsigned n, mapped, inverse, avx; } kernels[] = {
        {ff_tx_fft2_float_sse3, 2, 0, 0, 0}, {ff_tx_fft4_fwd_float_sse2, 4, 0, 0, 0},
        {ff_tx_fft4_inv_float_sse2, 4, 0, 1, 0}, {ff_tx_fft8_float_sse3, 8, 1, 0, 0},
        {ff_tx_fft8_ns_float_sse3, 8, 0, 0, 0}, {ff_tx_fft8_float_avx, 8, 1, 0, 1},
        {ff_tx_fft8_ns_float_avx, 8, 0, 0, 1},
    };
    uint8_t *stock = av_malloc(320), *vive = av_malloc(320);
    int map[8];
    AVTXContext context = { .map = map };
    unsigned trials = 0;
    for (unsigned k = 0; k < FF_ARRAY_ELEMS(kernels); k++) {
        const struct Kernel *kernel = &kernels[k];
        for (int env = 0; env < 16; env++) {
            unsigned csr = (_mm_getcsr() & ~(0x6000 | 0x8040 | 0x3f)) |
                           ((env & 3) << 13) | ((env & 4) << 4) | ((env & 8) << 12);
            for (unsigned pattern = 0; pattern < 3; pattern++)
                for (int alias = 0; alias < 5; alias++)
                    for (unsigned seed = 0; seed < 9; seed++) {
                        const size_t origins[] = {0, 128, 96, 160, 64};
                        const size_t input = 128, output = origins[alias];
                        uint32_t state = (3713 * seed + 1) * (pattern + 1);
                        memset(stock, 0xa7, 320);
                        for (unsigned i = 0; i < 2 * kernel->n; i++) {
                            state = 1664525 * state + 1013904223;
                            uint32_t x = sample(state, pattern);
                            memcpy(stock + input + 4*i, &x, 4);
                        }
                        for (unsigned i = 0; i < kernel->n; i++)
                            map[i] = (i * ((seed & 3) * 2 + 1) + seed) % kernel->n;
                        memcpy(vive, stock, 320);
                        _mm_setcsr(csr);
                        kernel->run(&context, stock + output, stock + input, 8);
                        unsigned flags = _mm_getcsr() & 0x3f;
                        _mm_setcsr(csr);
                        ff_vive_x86_fft_fixed(&context, vive + output, vive + input, kernel->n,
                                              kernel->mapped, kernel->inverse, kernel->avx, 0);
                        unsigned got = _mm_getcsr() & 0x3f;
                        if (memcmp(stock, vive, 320) || flags != got) {
                            size_t at = 0; while (at < 320 && stock[at] == vive[at]) at++;
                            fprintf(stderr, "kernel=%u env=%d pattern=%u alias=%d seed=%u byte=%zu flags=%x/%x\n",
                                    k, env, pattern, alias, seed, at, flags, got);
                            for (unsigned z=0; z < 2 * kernel->n; z++) {
                                uint32_t x, y; memcpy(&x, stock+output+4*z,4); memcpy(&y,vive+output+4*z,4);
                                if(x!=y)fprintf(stderr,"lane %u: %08x != %08x\n",z,x,y);
                            }
                            return 1;
                        }
                        trials++;
                    }
        }
    }
    printf("%u x86 transforms, 7 entry points, 16 rounding/DAZ/FTZ combinations\n", trials);
    av_free(stock); av_free(vive);
    return 0;
}
