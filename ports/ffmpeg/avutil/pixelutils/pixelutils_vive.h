/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_pixelutils.h>
#include "libavutil/avassert.h"
#include "libavutil/log.h"
#include "libavutil/macros.h"
#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/cpu.h"
#include "libavutil/x86/cpu.h"
#endif

#if CONFIG_PIXELUTILS
typedef struct VSadView {
    const uint8_t *base;
    size_t extent;
    size_t first;
} VSadView;

static inline VSadView vsad_view(const uint8_t *row, ptrdiff_t stride, unsigned side)
{
    const ptrdiff_t last = ((ptrdiff_t)side - 1) * stride;
    return last < 0 ? (VSadView){ row + last, (size_t)-last + side, (size_t)-last }
                    : (VSadView){ row, (size_t)last + side, 0 };
}

#define VSAD_CALLBACK(fn, side, kernel) \
static int fn(const uint8_t *src1, ptrdiff_t stride1, const uint8_t *src2, ptrdiff_t stride2) \
{ \
    VSadView a = vsad_view(src1, stride1, side), b = vsad_view(src2, stride2, side); \
    uint64_t sum; \
    av_assert0(vive_sad_##kernel(a.base, a.extent, b.base, b.extent, a.first, b.first, stride1, stride2, &sum)); \
    return (int)sum; \
}
VSAD_CALLBACK(vsad_2, 2, two)
VSAD_CALLBACK(vsad_4, 4, four)
VSAD_CALLBACK(vsad_8, 8, eight)
VSAD_CALLBACK(vsad_16, 16, sixteen)
VSAD_CALLBACK(vsad_32, 32, thirtytwo)
VSAD_CALLBACK(vsad_8_alt, 8, eight)
VSAD_CALLBACK(vsad_16_uu, 16, sixteen)
VSAD_CALLBACK(vsad_16_au, 16, sixteen)
VSAD_CALLBACK(vsad_16_aa, 16, sixteen)
VSAD_CALLBACK(vsad_32_uu, 32, thirtytwo)
VSAD_CALLBACK(vsad_32_au, 32, thirtytwo)
VSAD_CALLBACK(vsad_32_aa, 32, thirtytwo)
VSAD_CALLBACK(vsad_32_wide_uu, 32, thirtytwo)
VSAD_CALLBACK(vsad_32_wide_au, 32, thirtytwo)
VSAD_CALLBACK(vsad_32_wide_aa, 32, thirtytwo)
#undef VSAD_CALLBACK

/* The upstream test includes this translation unit to get the scalar group. */
static const av_pixelutils_sad_fn sad_c[] = { vsad_2, vsad_4, vsad_8, vsad_16, vsad_32 };
static const av_pixelutils_sad_fn vsad_dispatched[] = {
    vsad_8_alt, vsad_16_uu, vsad_16_au, vsad_16_aa, vsad_32_uu, vsad_32_au, vsad_32_aa,
    vsad_32_wide_uu, vsad_32_wide_au, vsad_32_wide_aa
};
#endif

av_pixelutils_sad_fn av_pixelutils_get_sad_fn(int w_bits, int h_bits, int aligned, void *log_ctx)
{
#if CONFIG_PIXELUTILS
    unsigned features = 0;
    uint64_t id;
#if ARCH_X86 && HAVE_X86ASM
    int cpu = av_get_cpu_flags();
    features = !!EXTERNAL_MMXEXT(cpu) | (!!EXTERNAL_SSE2(cpu) << 1) | (!!EXTERNAL_AVX2_FAST(cpu) << 2);
#endif
    if (!vive_sad_variant(w_bits, h_bits, aligned, features, &id)) return NULL;
    return id < FF_ARRAY_ELEMS(sad_c) ? sad_c[id] : vsad_dispatched[id - FF_ARRAY_ELEMS(sad_c)];
#else
    av_log(log_ctx, AV_LOG_ERROR, "pixelutils support is required but libavutil is not compiled with it\n");
    return NULL;
#endif
}
