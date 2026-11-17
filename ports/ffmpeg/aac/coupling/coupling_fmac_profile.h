/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included next to vector_fmac_scalar_c so the original libavutil object can
 * identify its private callback. An installed custom DSP remains native. */
#include <fenv.h>
#include "vive_aac_coupling.h"
#include "libavutil/mem_internal.h"
#include "libavutil/thread.h"

#if ARCH_X86 && HAVE_SSE_EXTERNAL
void ff_vector_fmac_scalar_sse(float *, const float *, float, int);
#endif
#if ARCH_X86 && HAVE_AVX_EXTERNAL
void ff_vector_fmac_scalar_avx(float *, const float *, float, int);
#endif
#if ARCH_X86 && HAVE_FMA3_EXTERNAL
void ff_vector_fmac_scalar_fma3(float *, const float *, float, int);
#endif
#if ARCH_AARCH64 && HAVE_NEON
void ff_vector_fmac_scalar_neon(float *, const float *, float, int);
#endif

static AVOnce cce_fmac_once = AV_ONCE_INIT;
static int cce_fmac_scalar = -1;

static void cce_detect_fmac(void)
{
    DECLARE_ALIGNED(32, float, src)[2048];
    DECLARE_ALIGNED(32, float, dst)[2048];
    void (*volatile callback)(float *, const float *, float, int) = vector_fmac_scalar_c;
    int split = 1, fused = 1;
    fenv_t saved;

    if (feholdexcept(&saved))
        return;
    if (!fesetround(FE_TONEAREST)) {
        for (int n = 1024; n <= 2048; n *= 2) {
            for (int i = 0; i < n; i++) {
                src[i] = 0x1.000002p0f;
                dst[i] = -1.0f;
            }
            callback(dst, src, 0x1.fffffcp-1f, n);
            for (int i = 0; i < n; i++) {
                split &= dst[i] == 0.0f;
                fused &= dst[i] == -0x1p-46f;
            }
        }
        if (split || fused)
            cce_fmac_scalar = fused;
    }
    fesetenv(&saved);
}

int avpriv_vive_aac_fmac_profile(const AVFloatDSPContext *dsp);
int avpriv_vive_aac_fmac_profile(const AVFloatDSPContext *dsp)
{
    if (dsp->vector_fmac_scalar == vector_fmac_scalar_c) {
        ff_thread_once(&cce_fmac_once, cce_detect_fmac);
        return cce_fmac_scalar;
    }
#if ARCH_X86 && HAVE_SSE_EXTERNAL
    if (dsp->vector_fmac_scalar == ff_vector_fmac_scalar_sse)
        return VIVE_CCE_SSE;
#endif
#if ARCH_X86 && HAVE_AVX_EXTERNAL
    if (dsp->vector_fmac_scalar == ff_vector_fmac_scalar_avx)
        return VIVE_CCE_AVX;
#endif
#if ARCH_X86 && HAVE_FMA3_EXTERNAL
    if (dsp->vector_fmac_scalar == ff_vector_fmac_scalar_fma3)
        return VIVE_CCE_FMA3;
#endif
#if ARCH_AARCH64 && HAVE_NEON
    if (dsp->vector_fmac_scalar == ff_vector_fmac_scalar_neon)
        return VIVE_CCE_NEON;
#endif
    return -1;
}
