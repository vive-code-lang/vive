/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in the same translation unit as FFmpeg's YUV2ANYX_GBRAP_CASES. */
#include <swso_high_gbr_bind.h>

void ff_vive_sws_bind_high_gbr(SwsInternal *c, yuv2anyX_fn original)
{
#if ARCH_X86_64
    /* Recover the registered row width from the callback itself. The last
     * rows can still select FFmpeg's exact-width scalar callback. */
#undef YUV2ANYX_FUNC_CASE
#define YUV2ANYX_FUNC_CASE(fmt, name, unused)                                      \
    case fmt:                                                                      \
        if (HAVE_AVX2_EXTERNAL && original == ff_yuv2##name##_full_X_avx2)         \
            c->yuv2anyX = ff_vive_sws_gbr8;                                        \
        else if ((HAVE_SSE4_EXTERNAL && original == ff_yuv2##name##_full_X_sse4) ||\
                 (HAVE_SSE2_EXTERNAL && original == ff_yuv2##name##_full_X_sse2))  \
            c->yuv2anyX = ff_vive_sws_gbr4;                                        \
        break;
    switch (c->opts.dst_format) {
    YUV2ANYX_GBRAP_CASES(unused)
    default:
        break;
    }
#undef YUV2ANYX_FUNC_CASE
#endif
}
