/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavcodec/lpc.h"
#include "libavutil/cpu.h"

/* An odd short Hann transform can read the high lane retained from its
 * predecessor. Observe successive calls without reopening the LPC context. */
static int reflection_history(unsigned cpu, unsigned direction)
{
    const int sizes[] = {96, 63, 17, 65, 32, 1, 8, 33};
    LPCContext ctx = {0};
    float samples[128];
    double refs[12];
    uint32_t noise = 77;
    if (ff_lpc_init(&ctx, 128, 12, FF_LPC_TYPE_LEVINSON) < 0)
        return 1;
    for (unsigned step = 0; step < sizeof(sizes) / sizeof(*sizes); ++step) {
        int n = sizes[step], order = n < 12 ? n : 12;
        for (int i = 0; i < n; ++i) {
            noise = 1664525u * noise + 1013904223u;
            samples[i] = (int32_t)noise / 16777216.0f;
        }
        feclearexcept(FE_ALL_EXCEPT);
        feraiseexcept(FE_DIVBYZERO);
        double gain = ff_lpc_calc_ref_coefs_f(&ctx, samples, n, order, refs);
        int flags = fetestexcept(FE_ALL_EXCEPT);
        for (int i = 0; i <= order; ++i) {
            uint64_t bits;
            memcpy(&bits, i == order ? &gain : refs + i, sizeof(bits));
            printf("history %u %u %u %d %016" PRIx64 " %x\n",
                   cpu, direction, step, i, bits, flags);
        }
    }
    ff_lpc_end(&ctx);
    return 0;
}

/* Observe callbacks including guard samples, which are zero inside LPCContext
 * but may contain data when the DSP API is called directly. */
int main(void)
{
    const int dirs[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    const int lengths[] = {1, 2, 3, 17, 64, 65, 127}, lags[] = {0, 1, 4, 7, 12, 16, 31};
    const int masks[] = {-1, 0,
#if ARCH_X86
                         AV_CPU_FLAG_SSE2,
#endif
    };
    _Alignas(32) double padded[176], window[128], coeff[32];
    _Alignas(32) int32_t source[130];
    uint32_t random = 0x7343;
    for (int i = 0; i < 176; ++i) {
        random = 1664525u * random + 1013904223;
        padded[i] = (int32_t)random / 65536.0;
        if (i < 130) source[i] = (int32_t)random;
    }
    for (unsigned c = 0; c < sizeof(masks) / sizeof(*masks); ++c) {
        av_force_cpu_flags(masks[c]);
        for (unsigned d = 0; d < 4; ++d) {
            fesetround(dirs[d]);
            if (reflection_history(c, d)) return 1;
            for (unsigned k = 0; k < sizeof(lengths) / sizeof(*lengths); ++k) {
                for (unsigned l = 0; l < sizeof(lags) / sizeof(*lags); ++l) {
                    int n = lengths[k], lag = lags[l];
                    LPCContext ctx = {0};
                    if (ff_lpc_init(&ctx,n,lag,FF_LPC_TYPE_LEVINSON) < 0) return 1;
                    for (int off = 0; off < 2; ++off) {
                        memset(coeff, 0x5a, sizeof(coeff));
                        feclearexcept(FE_ALL_EXCEPT);
                        feraiseexcept(FE_DIVBYZERO);
                        ctx.lpc_apply_welch_window(source+off,n,window);
                        ctx.lpc_compute_autocorr(padded+40+off,n,lag,coeff);
                        int flags = fetestexcept(FE_ALL_EXCEPT);
                        for (int i = 0; i < n+lag+1; ++i) {
                            uint64_t bits;
                            memcpy(&bits, i < n ? window+i : coeff+i-n, sizeof(bits));
                            printf("%u %u %d %d %d %d %016" PRIx64 " %x\n",c,d,n,lag,off,i,bits,flags);
                        }
                    }
                    ff_lpc_end(&ctx);
                }
            }
        }
    }
    return ferror(stdout) ? 1 : 0;
}
