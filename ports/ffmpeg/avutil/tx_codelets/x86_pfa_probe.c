/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <immintrin.h>
#include "libavutil/mem.h"
#include "libavutil/tx_priv.h"

static uint32_t sample(uint32_t *seed, int kind)
{
    static const uint32_t edge[] = {0, 0x80000000, 1, 0x807fffff, 0x7f800000,
        0xff800000, 0x7fc01234, 0xffc04321, 0x7f800033, 0xff800099, 0x7f7fffff};
    uint32_t x = *seed = 1664525 * *seed + 1013904223;
    if (kind == 1) return x;
    if (kind == 2) return edge[x % FF_ARRAY_ELEMS(edge)];
    return (x & 0x807fffff) | (110 + (x >> 27)) << 23;
}

/* A separate stock process supplies complete addressable storage, map and
 * exception flags as the reference. Drive the selected public av_tx_fn. */
int main(void)
{
    unsigned before = _mm_getcsr();
    int n, inverse, stride, layout, rounding, flush, kind;
    while (scanf("%d %d %d %d %d %d %d", &n, &inverse, &stride, &layout,
                 &rounding, &flush, &kind) == 7) {
        AVTXContext *ctx = NULL;
        av_tx_fn fn;
        float scale = 1.0f;
        if (av_tx_init(&ctx, &fn, AV_TX_FLOAT_FFT, inverse, n, &scale, AV_TX_INPLACE) < 0)
            return 1;
        const char *wanted = n == 15 ? "fft15_float_avx2" : "fft_pfa_15xM_float_avx2";
        if (strcmp(ctx->cd_self->name, wanted)) {
            fprintf(stderr, "selected %s instead of %s\n", ctx->cd_self->name, wanted);
            return 2;
        }
        size_t size = n * 64u + 256;
        uint8_t *data = av_malloc(size);
        if (!data) return 1;
        size_t target = n * 32u, source = layout ? target - 8u * (layout - 1) : 64;
        uint32_t seed = 491u + 29u * n + kind;
        for (size_t i = 0; i < size; i++) data[i] = i * 37u + 13u;
        for (int i = 0; i < 2*n; i++) {
            uint32_t bits = sample(&seed, kind);
            memcpy(data + source + 4*i, &bits, sizeof(bits));
        }
        _mm_setcsr((before & ~0xe07f) | (rounding << 13) | (flush ? 0x8040 : 0));
        fn(ctx, data + target, data + source, stride);
        uint32_t exceptions = _mm_getcsr() & 63;
        _mm_setcsr(before);
        size_t map_bytes = n * (n == 15 ? 1u : 2u) * sizeof(*ctx->map);
        uint64_t bytes = size + map_bytes + sizeof(exceptions);
        if (fwrite(&bytes, sizeof(bytes), 1, stdout) != 1 ||
            fwrite(&exceptions, sizeof(exceptions), 1, stdout) != 1 ||
            fwrite(ctx->map, map_bytes, 1, stdout) != 1 || fwrite(data, size, 1, stdout) != 1)
            return 3;
        fflush(stdout);
        av_free(data);
        av_tx_uninit(&ctx);
    }
    return 0;
}
