/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include "config.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/faandct.h"
#include "libavcodec/fdctdsp.h"
#include "libavutil/cpu.h"
#include "libavutil/macros.h"
#if ARCH_AARCH64 && HAVE_NEON
#include "libavcodec/aarch64/fdct.h"
#define VECTOR_TRANSFORM ff_fdct_neon
#elif ARCH_X86 && HAVE_SSE2_INLINE
#include "libavcodec/x86/fdct.h"
#define VECTOR_TRANSFORM ff_fdct_sse2
#elif ARCH_PPC && HAVE_ALTIVEC
#include "libavcodec/ppc/fdct.h"
#define VECTOR_TRANSFORM ff_fdct_altivec
#endif

typedef void (*Transform)(int16_t *);
static const char *name(Transform fn)
{
#define ENTRY(symbol) if (fn == symbol) return #symbol
    ENTRY(ff_jpeg_fdct_islow_8);
    ENTRY(ff_jpeg_fdct_islow_10);
    ENTRY(ff_fdct248_islow_8);
    ENTRY(ff_fdct248_islow_10);
    ENTRY(ff_fdct_ifast);
    ENTRY(ff_fdct_ifast248);
#if CONFIG_FAANDCT
    ENTRY(ff_faandct);
    ENTRY(ff_faandct248);
#endif
#ifdef VECTOR_TRANSFORM
    if (fn == VECTOR_TRANSFORM)
        return AV_STRINGIFY(VECTOR_TRANSFORM);
#endif
#undef ENTRY
    return NULL;
}

#ifdef VECTOR_TRANSFORM
static int vector_edges(FILE *coefficients, Transform transform)
{
    const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    fenv_t caller;
    if (fegetenv(&caller))
        return 1;
    for (unsigned m = 0; m < sizeof(modes) / sizeof(*modes); m++) {
        for (int pattern = 0; pattern < 3; pattern++) {
            _Alignas(32) int16_t block[64] = { 1 };
            if (pattern == 1) {
                for (int i = 0; i < 64; i++)
                    block[i] = ((i ^ (i / 8)) & 1) ? INT16_MAX - i * i : INT16_MIN + i * 31;
            } else if (pattern == 2) {
                /* VSX coefficient 15 crosses a rounding boundary for this block. */
                uint32_t sample = 2624141889u;
                for (int i = 0; i < 64; i++) {
                    sample = sample * 1664525u + 1013904223u;
                    block[i] = (int)(sample >> 17) - 16384;
                }
            }
            if (fesetround(modes[m]) || feclearexcept(FE_ALL_EXCEPT) || feraiseexcept(FE_DIVBYZERO))
                return 1;
            transform(block);
            printf(" %d/%d", fegetround(), fetestexcept(FE_ALL_EXCEPT));
            if (fwrite(block, sizeof(block), 1, coefficients) != 1)
                return 1;
        }
    }
    return fesetenv(&caller);
}
#endif

int main(int argc, char **argv)
{
    const int depths[] = { -1, 0, 8, 9, 10, 12 };
    const int choices[] = { FF_DCT_AUTO, FF_DCT_FASTINT, FF_DCT_INT, FF_DCT_FAAN,
                            FF_DCT_MMX, FF_DCT_NEON, FF_DCT_ALTIVEC, 99 };
    int detected = av_get_cpu_flags();
    uint32_t random = 7618519;
    FILE *coefficients = argc == 2 ? fopen(argv[1], "wb") : NULL;
    if (!coefficients)
        return 1;
    for (int cpu = 0; cpu < 2; cpu++) {
        av_force_cpu_flags(cpu ? detected : 0);
        for (unsigned d = 0; d < sizeof(depths) / sizeof(*depths); d++) {
            for (unsigned a = 0; a < sizeof(choices) / sizeof(*choices); a++) {
                AVCodecContext avctx = { 0 };
                FDCTDSPContext dsp;
                avctx.bits_per_raw_sample = depths[d];
                avctx.dct_algo = choices[a];
                ff_fdctdsp_init(&dsp, &avctx);
                if (!name(dsp.fdct) || !name(dsp.fdct248))
                    return 2;
                printf("%d %d %d %s %s", cpu, depths[d], choices[a],
                       name(dsp.fdct), name(dsp.fdct248));
#ifdef VECTOR_TRANSFORM
                if (cpu && depths[d] == 8 && choices[a] == FF_DCT_AUTO && dsp.fdct == VECTOR_TRANSFORM
                    && vector_edges(coefficients, dsp.fdct))
                    return 4;
#endif
                putchar('\n');
                for (int test = 0; test < 24; test++) {
                    _Alignas(32) int16_t block[64];
                    for (int i = 0; i < 64; i++) {
                        random = random * 1664525u + 1013904223u;
                        block[i] = (int)(random >> 22) - 512;
                    }
                    (test & 1 ? dsp.fdct248 : dsp.fdct)(block);
                    if (fwrite(block, sizeof(block), 1, coefficients) != 1)
                        return 3;
                }
            }
        }
    }
    return fclose(coefficients) != 0;
}
