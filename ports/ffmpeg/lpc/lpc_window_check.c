/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <fenv.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "lpc_arithmetic.h"
#include "libavcodec/lpc.h"
#include "libavutil/intreadwrite.h"

bool vive_ff_lpc_autocorr(const uint8_t *, size_t, uint8_t *, size_t,
                            uint8_t *, size_t, uint64_t, uint64_t,
                            uint64_t, uint64_t);

static int compare(const char *stage, const double *stock, const uint8_t *surface,
                   int length, int count, int lag, unsigned mode)
{
    for (int i = 0; i < length; ++i) {
        uint64_t expected, actual = AV_RL64(surface + i * 8);
        memcpy(&expected, &stock[i], sizeof(expected));
        if (actual != expected) {
            fprintf(stderr, "%s n=%d lag=%d mode=%u i=%d stock=%016" PRIx64
                    " surface=%016" PRIx64 "\n", stage, count, lag, mode, i,
                    expected, actual);
            return 1;
        }
    }
    return 0;
}

static int check_rounding(int available, int rounding, unsigned *comparisons)
{
    static const int sizes[] = {
        2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 31, 32,
        33, 63, 64, 65, 97, 127, 128, 192, 257, 512, 1152, 4095, 4608
    };
    static const int orders[] = { 1, 2, 3, 4, 7, 8, 10, 12, 16, 24, 31, 32 };
    int32_t samples[4608];
    uint8_t window[sizeof(double) * 4608], autoc[sizeof(double) * 33];
    uint32_t random = 19;
    double reference[33];
    int masks[] = { available,
#if ARCH_X86
                    0, available & (AV_CPU_FLAG_SSE2 | AV_CPU_FLAG_SSE | AV_CPU_FLAG_MMX),
#elif ARCH_RISCV && HAVE_RVV && defined(__riscv_vector) && defined(__riscv_zbb)
                    0, available | AV_CPU_FLAG_RVV_F64 | AV_CPU_FLAG_RVB,
#endif
    };
    for (int i = 0; i < 4608; ++i) {
        random = 1664525 * random + 1013904223;
        memcpy(&samples[i], &random, 4);
    }
    for (size_t cpu = 0; cpu < sizeof(masks) / sizeof(*masks); ++cpu) {
        av_force_cpu_flags(masks[cpu]);
        if (fesetround(rounding))
            return 2;
        for (size_t n = 0; n < sizeof(sizes) / sizeof(*sizes); ++n)
            for (size_t k = 0; k < sizeof(orders) / sizeof(*orders); ++k) {
                int count = sizes[n], lag = orders[k];
                if (lag >= count)
                    continue;
                LPCContext ctx = { 0 };
                if (ff_lpc_init(&ctx, count, lag, FF_LPC_TYPE_LEVINSON) < 0)
                    return 2;
                unsigned mode = vive_lpc_arithmetic(lag);
                feclearexcept(FE_ALL_EXCEPT);
                feraiseexcept(FE_DIVBYZERO);
                ctx.lpc_apply_welch_window(samples, count, ctx.windowed_samples);
                ctx.lpc_compute_autocorr(ctx.windowed_samples, count, lag, reference);
                int stock_flags = fetestexcept(FE_ALL_EXCEPT);
                feclearexcept(FE_ALL_EXCEPT);
                feraiseexcept(FE_DIVBYZERO);
                bool ok = vive_ff_lpc_autocorr((const uint8_t *)samples, count * 4,
                    window, count * 8, autoc, sizeof(autoc), count, lag, HAVE_BIGENDIAN, mode);
                if (!ok) {
                    fprintf(stderr, "Surface refused n=%d lag=%d mode=%u rounding=%d\n",
                            count, lag, mode, rounding);
                    return 1;
                }
                int flags = fetestexcept(FE_ALL_EXCEPT);
                if (flags != stock_flags || fegetround() != rounding) {
                    fprintf(stderr, "FP state n=%d lag=%d mode=%u rounding=%d flags=%#x/%#x\n",
                            count, lag, mode, rounding, flags, stock_flags);
                    return 1;
                }
                if (compare("Welch", ctx.windowed_samples, window, count, count, lag, mode)
                    || compare("autocorrelation", reference, autoc, lag + 1, count, lag, mode)) {
                    fprintf(stderr, "rounding=%d\n", rounding);
                    return 1;
                }
                ff_lpc_end(&ctx);
                ++*comparisons;
            }
    }
    return 0;
}

int main(void)
{
    int available = av_get_cpu_flags();
    int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    unsigned comparisons = 0;
    for (size_t i = 0; i < sizeof(modes) / sizeof(*modes); ++i) {
        int ret = check_rounding(available, modes[i], &comparisons);
        if (ret)
            return ret;
    }
    printf("%u stock window and autocorrelation comparisons passed\n", comparisons);
    return 0;
}
