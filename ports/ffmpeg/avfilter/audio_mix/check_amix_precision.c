/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <fenv.h>
#include <stdint.h>
#include <string.h>
#include "libavutil/mem.h"
#include "amix_precision.h"
#include "amix_samples.h"

/* Force the product to round before adding on machines whose native DSP
 * otherwise contracts every MAC. These two callbacks model its FP contract. */
#define SPLIT(name, T)                                                        \
    static void name(T *dst, const T *src, T gain, int count)                 \
    {                                                                         \
        for (int i = 0; i < count; ++i) {                                     \
            volatile T product = src[i] * gain;                               \
            dst[i] += product;                                                \
        }                                                                     \
    }
SPLIT(split32, float)
SPLIT(split64, double)

int main(void)
{
    const AVFloatDSPContext split = {.vector_fmac_scalar = split32, .vector_dmac_scalar = split64};
    AVFloatDSPContext *native = avpriv_float_dsp_alloc(0);
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    fenv_t saved;
    fegetenv(&saved);
    for (int wide = 0; wide <= 1; ++wide) {
        int fused = amix_fused(native, wide);
        for (int path = 0; path < 2; ++path) {
            const AVFloatDSPContext *provider = path ? native : &split;
            for (unsigned m = 0; m < sizeof(modes) / sizeof(*modes); ++m) {
                fesetround(modes[m]);
                feclearexcept(FE_ALL_EXCEPT);
                feraiseexcept(FE_INVALID);
                int actual = amix_fused(provider, wide);
                assert(actual == (path ? fused : 0));
                assert(fegetround() == modes[m] && fetestexcept(FE_ALL_EXCEPT) == FE_INVALID);
                _Alignas(64) float x[16], y[16];
                _Alignas(64) double xd[16], yd[16];
                for (int i = 0; i < 16; ++i) {
                    x[i] = 0x1.000002p0f;
                    y[i] = -0x1.000004p0f;
                    xd[i] = 0x1.0000000000001p0;
                    yd[i] = -0x1.0000020000001p0;
                }
                uint8_t checked[sizeof(yd)];
                const uint16_t order = 1;
                uint64_t width = wide ? 8 : 4;
                size_t size = 16 * width;
                const void *src = wide ? (const void *)xd : (const void *)x;
                void *dst = wide ? (void *)yd : (void *)y;
                memcpy(checked, dst, size);
                if (wide)
                    provider->vector_dmac_scalar(yd, xd, 0x1.000002p0, 16);
                else
                    provider->vector_fmac_scalar(y, x, 0x1.000002p0f, 16);
                assert(vive_amix_accumulate(src, size, checked, size, width,
                                            !*(const uint8_t *)&order, 0x3f800001, actual));
                assert(!memcmp(dst, checked, size));
            }
        }
    }
    av_free(native);
    fesetenv(&saved);
}
