/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"
#include "libavutil/tx_priv.h"

#if ARCH_X86_64 && HAVE_AVX2_EXTERNAL
#include <xmmintrin.h>
void ff_tx_mdct_inv_float_avx2(AVTXContext *, void *, void *, ptrdiff_t);

#if HAVE_MMAP
#include <sys/mman.h>
#include <unistd.h>

/* Commit only the pages holding the sixteen inputs. Guard space on either
 * side catches signed-32-bit hardware gathers wrapping around the base. */
static int wide_stride(ptrdiff_t stride)
{
    const int n = 16;
    const size_t page = sysconf(_SC_PAGESIZE), guard = UINT64_C(1) << 32;
    const ptrdiff_t last = (n - 1) * stride, lo = FFMIN(0, last), hi = FFMAX(0, last);
    const size_t reserved = 2 * guard + (size_t)(hi - lo) + 2 * page;
    uint8_t *raw = mmap(NULL, reserved, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) return 77;
    uintptr_t origin = FFALIGN((uintptr_t)(raw + guard - lo), page);
    for (int i = 0; i < n; i++) {
        uintptr_t address = origin + i * stride;
        uintptr_t first = address & ~(page - 1), end = FFALIGN(address + sizeof(float), page);
        if (mprotect((void *)first, end - first, PROT_READ | PROT_WRITE) < 0) return 77;
        float sample = (i * 13 + 3) * (i & 1 ? -0.47f : 1.3125f);
        memcpy((void *)address, &sample, sizeof(sample));
    }
    AVTXContext *ctx = NULL;
    av_tx_fn run = NULL;
    uint8_t *out = av_malloc(2 * page);
    if (!out) abort();
    memset(out, 0xa5, 2 * page);
    int status = av_tx_init(&ctx, &run, AV_TX_FLOAT_MDCT, 1, n, NULL, 0);
    if (status < 0 || run != ff_tx_mdct_inv_float_avx2) return 77;
    run(ctx, out + page, (void *)origin, stride);
    for (size_t i = 0; i < 2 * page; i++)
        if ((i < page || i >= page + n * sizeof(float)) && out[i] != 0xa5) abort();
    fwrite(out + page, sizeof(float), n, stdout);
    av_tx_uninit(&ctx);
    av_free(out);
    munmap(raw, reserved);
    return ferror(stdout) != 0;
}
#endif

static void observe(int n, ptrdiff_t stride, int scale, int rounding, int pattern, int unaligned)
{
    const int rounds[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    const float gains[] = {1.0f, -0.75f, 0.03125f};
    AVTXContext *ctx = NULL;
    av_tx_fn run = NULL;
    fesetround(rounds[rounding % 4]);
    unsigned csr = _mm_getcsr() & ~((1U << 6) | (1U << 15));
    _mm_setcsr(csr | ((rounding & 4) ? 1U << 6 : 0) | ((rounding & 8) ? 1U << 15 : 0));
    int status = av_tx_init(&ctx, &run, AV_TX_FLOAT_MDCT, 1, n, &gains[scale],
                            unaligned ? AV_TX_UNALIGNED : 0);
    int selected = status >= 0 && run == ff_tx_mdct_inv_float_avx2;
    int header[] = {status, selected};
    fwrite(header, sizeof(header), 1, stdout);
    if (selected) {
        const size_t align = av_cpu_max_align(), width = sizeof(float);
        const ptrdiff_t last = (n-1)*stride, lo = FFMIN(0, last), hi = FFMAX(0, last);
        const size_t span = hi - lo + width, output = (size_t)n * width;
        uint8_t *allocation = av_malloc(span + 3*align), *out = av_malloc(output + 2*align);
        if (!allocation || !out) abort();
        uint8_t *src = (uint8_t *)FFALIGN((uintptr_t)(allocation + align - lo), align);
        memset(allocation, 0xb4, span + 3*align);
        memset(out, 0x5d, output + 2*align);
        const uint32_t edge[] = {0, 0x80000000, 1, 0x80000003, 0x007fffff, 0x00800001,
            0x3f800001, 0x3effffff, 0xc22fffff, 0x36400001, 0x437fffde, 0xbf7fffff};
        const uint32_t exceptional[] = {0x7f800000, 0xff800000, 0x7fc01234, 0xffc04321,
            0x7f800033, 0xff800099, 0x7f7fffff, 0, 0x80000000, 0x3f800000};
        uint32_t seed = 179u * n + pattern + 1;
        for (int i = 0; i < n; ++i) {
            seed = 1664525u * seed + 1013904223u;
            uint32_t x = pattern == 2 ? exceptional[seed % FF_ARRAY_ELEMS(exceptional)] :
                         pattern ? edge[seed % FF_ARRAY_ELEMS(edge)] :
                         av_float2int((float)((double)(int32_t)seed / 0x1p17));
            memcpy(src + i*stride, &x, width);
        }
        feclearexcept(FE_ALL_EXCEPT);
        run(ctx, out + align, src, stride);
        unsigned exceptions = _mm_getcsr() & 0x3f;
        unsigned changed = 0;
        for (size_t i = 0; i < align; i++)
            changed += (out[i] != 0x5d) + (out[align + output + i] != 0x5d);
        char child[64] = {};
        if (ctx->sub[0].cd_self->name)
            snprintf(child, sizeof(child), "%s", ctx->sub[0].cd_self->name);
        fwrite(&changed, sizeof(changed), 1, stdout);
        fwrite(child, sizeof(child), 1, stdout);
        fwrite(&exceptions, sizeof(exceptions), 1, stdout);
        fwrite(ctx->map, sizeof(*ctx->map), n, stdout);
        fwrite(ctx->exp, sizeof(float), 2*n, stdout);
        fwrite(out + align, 1, output, stdout);
        av_free(allocation);
        av_free(out);
    }
    av_tx_uninit(&ctx);
}
#endif

int main(int argc, char **argv)
{
#if ARCH_X86_64 && HAVE_AVX2_EXTERNAL
    int actual = av_get_cpu_flags();
    if (!(actual & AV_CPU_FLAG_AVX2)) return 77;
    if (argc == 3 && !strcmp(argv[1], "wide")) {
#if HAVE_MMAP
        av_force_cpu_flags(actual & ~(AV_CPU_FLAG_AVXSLOW | AV_CPU_FLAG_SLOW_GATHER));
        return wide_stride(strtoll(argv[2], NULL, 0));
#else
        return 77;
#endif
    }
    if (argc != 2) return 2;
    int mode = atoi(argv[1]);
    if (mode == 1) av_force_cpu_flags(actual & ~(AV_CPU_FLAG_AVXSLOW | AV_CPU_FLAG_SLOW_GATHER));
    if (mode == 2) av_force_cpu_flags(actual & ~AV_CPU_FLAG_AVX2);
    int n, step, scale, rounding, pattern, unaligned;
    while (scanf("%d%d%d%d%d%d", &n, &step, &scale, &rounding, &pattern, &unaligned) == 6) {
        observe(n, step, scale, rounding, pattern, unaligned);
        fflush(stdout);
    }
    return ferror(stdout) != 0;
#else
    return 77;
#endif
}
