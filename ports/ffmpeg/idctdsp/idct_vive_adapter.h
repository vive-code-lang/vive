/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "idct_vive.h"
#include "idct_families.h"
#include "libavutil/avassert.h"
#include "libavutil/cpu.h"
#if ARCH_AARCH64
#include "libavutil/aarch64/cpu.h"
#elif ARCH_ARM
#include "libavutil/arm/cpu.h"
#elif ARCH_X86
#include "libavutil/x86/cpu.h"
#elif ARCH_MIPS
#include "libavutil/mips/cpu.h"
#elif ARCH_PPC
#include "libavutil/ppc/cpu.h"
#elif ARCH_RISCV
#include "libavutil/riscv/cpu.h"
#elif ARCH_LOONGARCH
#include "libavutil/loongarch/cpu.h"
#endif

typedef struct ViveIDCTPixels {
    uint8_t *base;
    size_t bytes, first;
} ViveIDCTPixels;

static inline ViveIDCTPixels idct_span(uint8_t *dst, ptrdiff_t pitch, int side, int pixel_bytes)
{
    if (!dst)
        return (ViveIDCTPixels){0};
    ptrdiff_t tail = (side - 1) * pitch;
    size_t first = tail < 0 ? (size_t)-tail : 0;
    return (ViveIDCTPixels){ dst - first, (size_t)FFABS(tail) + side * pixel_bytes, first };
}

av_cold void ff_permute_scantable(uint8_t dst[64], const uint8_t src[64], const uint8_t perm[64])
{
    av_assert0(vive_idct_scan(src, 64, perm, 64, dst, 64));
}

av_cold void ff_init_scantable_permutation(uint8_t *dst, enum idct_permutation_type kind)
{
    uint64_t supported;
    av_assert0(vive_idct_permutation(dst, 64, kind, ARCH_X86 && HAVE_X86ASM,
                                      ARCH_X86_32 && HAVE_X86ASM, &supported));
    if (!supported)
        av_log(NULL, AV_LOG_ERROR, "Internal error, IDCT permutation not set\n");
}

static inline void idct_clamp(const int16_t *block, uint8_t *dst, ptrdiff_t pitch, int mode)
{
    ViveIDCTPixels pixels = idct_span(dst, pitch, 8, 1);
    av_assert0(vive_idct_pixels((const uint8_t *)block, 128, pixels.base, pixels.bytes,
                                8, pixels.first, pitch, mode, HAVE_BIGENDIAN));
}

void ff_put_pixels_clamped_c(const int16_t *block, uint8_t *restrict dst, ptrdiff_t pitch)
{
    idct_clamp(block, dst, pitch, 0);
}

void ff_add_pixels_clamped_c(const int16_t *block, uint8_t *restrict dst, ptrdiff_t pitch)
{
    idct_clamp(block, dst, pitch, 1);
}

static void idct_add_halfword(const int16_t *block, uint8_t *restrict dst, ptrdiff_t pitch)
{
    idct_clamp(block, dst, pitch, 3);
}

static void idct_arm_add(const int16_t *block, uint8_t *restrict dst, ptrdiff_t pitch)
{
    idct_clamp(block, dst, pitch, 5);
}

static void idct_signed_halfword(const int16_t *block, uint8_t *restrict dst, ptrdiff_t pitch)
{
    idct_clamp(block, dst, pitch, 4);
}

static void idct_signed_pixels(const int16_t *block, uint8_t *restrict dst, ptrdiff_t pitch)
{
    idct_clamp(block, dst, pitch, 2);
}

/* The callback table has no context argument. Its typed thunks bind one
 * arithmetic definition and plane layout at initialization. */
static av_always_inline void idct_transform(enum ViveIDCTFamily family, int action,
                                            int16_t *block, uint8_t *dst, ptrdiff_t pitch)
{
    uint8_t *data = (uint8_t *)block, work[256];
    int depth = family == IDCT_FAMILY_SIMPLE12 || family == IDCT_FAMILY_SSE12 ? 12 :
                family == IDCT_FAMILY_SIMPLE10 || family == IDCT_FAMILY_SSE10 || family == IDCT_FAMILY_STUDIO ? 10 : 8;
    int side = family == IDCT_FAMILY_REF4 ? 4 : family == IDCT_FAMILY_REF2 ? 2 : family == IDCT_FAMILY_REF1 ? 1 : 8;
    /* These native pixel callbacks accept a byte pitch and index uint16_t rows. */
    if (family == IDCT_FAMILY_SIMPLE10 || family == IDCT_FAMILY_SIMPLE12 || family == IDCT_FAMILY_STUDIO)
        pitch &= ~(ptrdiff_t)1;
    ViveIDCTPixels out = idct_span(dst, pitch, side, depth > 8 ? 2 : 1);
    bool ok;
    switch (family) {
    case IDCT_FAMILY_ARM_REF: case IDCT_FAMILY_REF8: case IDCT_FAMILY_REF4: case IDCT_FAMILY_REF2: case IDCT_FAMILY_REF1:
        ok = vive_idct_ref_image(data, 128, out.base, out.bytes, out.first, pitch, side, action, HAVE_BIGENDIAN, family == IDCT_FAMILY_ARM_REF);
        break;
    case IDCT_FAMILY_ALTIVEC:
        ok = vive_idct_ppc_transform(data, 128, work, sizeof(work), out.base, out.bytes,
                                    out.first, pitch, action, HAVE_BIGENDIAN);
        break;
    case IDCT_FAMILY_FAAN:
        ok = vive_idct_faan_transform(data, 128, work, sizeof(work), out.base, out.bytes,
                                     out.first, pitch, action, HAVE_BIGENDIAN);
        break;
    case IDCT_FAMILY_XVID: case IDCT_FAMILY_XVID_SSE: case IDCT_FAMILY_XVID_I386: case IDCT_FAMILY_XVID_MMI:
        ok = vive_idct_xvid_transform(data, 128, work, sizeof(work), out.base, out.bytes,
                                     out.first, pitch, action, family == IDCT_FAMILY_XVID_MMI ? 3 : family == IDCT_FAMILY_XVID_I386 ? 2 : family == IDCT_FAMILY_XVID_SSE, HAVE_BIGENDIAN);
        break;
    default: {
        int packed = family == IDCT_FAMILY_SSE8 || family == IDCT_FAMILY_SSE10 || family == IDCT_FAMILY_SSE12;
        int neon = family == IDCT_FAMILY_NEON8;
        int profile = packed ? 2 : neon ? 1 : family == IDCT_FAMILY_PACKED8 ? 3 :
                      family == IDCT_FAMILY_MSA ? 4 : family == IDCT_FAMILY_ARM_NEON ? 5 :
                      family == IDCT_FAMILY_ARMV6 ? 6 : family == IDCT_FAMILY_X86_PAIR ? 7 :
                      family == IDCT_FAMILY_MMI ? 8 : family == IDCT_FAMILY_ARM_SIMPLE ? 9 : 0;
        int wide = family == IDCT_FAMILY_STUDIO;
        ok = vive_idct_simple(data, wide ? 256 : 128, work, sizeof(work), out.base, out.bytes,
                              out.first, pitch, action, depth, wide, profile,
                              packed ? FF_IDCT_PERM_TRANSPOSE : (neon || profile == 5) ? FF_IDCT_PERM_PARTTRANS :
                              profile == 6 ? FF_IDCT_PERM_LIBMPEG2 : profile == 7 ? FF_IDCT_PERM_SIMPLE : FF_IDCT_PERM_NONE,
                              HAVE_BIGENDIAN);
        break;
    }}
    av_assert0(ok);
}

#define VIVE_RUN(name) static void idct_##name(int16_t *block) \
    { idct_transform(IDCT_FAMILY_##name, 0, block, NULL, 0); }
#define VIVE_IMAGE(name, action, mode) static void idct_##name##_##action(uint8_t *dst, ptrdiff_t pitch, int16_t *block) \
    { idct_transform(IDCT_FAMILY_##name, mode, block, dst, pitch); }
#define VIVE_ALL(name) VIVE_RUN(name) VIVE_IMAGE(name, put, 1) VIVE_IMAGE(name, add, 2)
VIVE_ALL(SIMPLE8)
VIVE_ALL(SIMPLE10)
VIVE_ALL(SIMPLE12)
VIVE_ALL(REF8)
VIVE_ALL(REF4)
VIVE_ALL(REF2)
VIVE_ALL(REF1)
VIVE_ALL(FAAN)
VIVE_ALL(XVID)
VIVE_ALL(XVID_SSE)
VIVE_ALL(NEON8)
VIVE_ALL(ALTIVEC)
VIVE_ALL(PACKED8)
VIVE_ALL(ARM_SIMPLE)
VIVE_ALL(ARM_REF)
VIVE_ALL(ARMV6)
VIVE_ALL(ARM_NEON)
VIVE_ALL(X86_PAIR)
VIVE_ALL(XVID_I386)
VIVE_ALL(MSA)
VIVE_ALL(MMI)
VIVE_ALL(XVID_MMI)
VIVE_ALL(SSE8)
VIVE_RUN(SSE10)
VIVE_IMAGE(SSE10, put, 1)
VIVE_RUN(SSE12)
VIVE_IMAGE(SSE12, put, 1)
VIVE_IMAGE(STUDIO, put, 1)
#undef VIVE_ALL
#undef VIVE_IMAGE
#undef VIVE_RUN

static const struct {
    void (*transform)(int16_t *);
    void (*put)(uint8_t *, ptrdiff_t, int16_t *);
    void (*add)(uint8_t *, ptrdiff_t, int16_t *);
} idct_callbacks[] = {
#define VIVE_ALL(name) [IDCT_FAMILY_##name] = { idct_##name, idct_##name##_put, idct_##name##_add }
    VIVE_ALL(SIMPLE8), VIVE_ALL(SIMPLE10), VIVE_ALL(SIMPLE12),
    VIVE_ALL(REF8), VIVE_ALL(REF4), VIVE_ALL(REF2), VIVE_ALL(REF1),
    VIVE_ALL(FAAN), VIVE_ALL(XVID), VIVE_ALL(XVID_SSE), VIVE_ALL(NEON8), VIVE_ALL(SSE8), VIVE_ALL(ALTIVEC), VIVE_ALL(PACKED8),
    VIVE_ALL(ARM_SIMPLE), VIVE_ALL(ARM_REF), VIVE_ALL(ARMV6), VIVE_ALL(ARM_NEON), VIVE_ALL(X86_PAIR), VIVE_ALL(XVID_I386), VIVE_ALL(MSA), VIVE_ALL(MMI), VIVE_ALL(XVID_MMI),
#undef VIVE_ALL
    [IDCT_FAMILY_SSE10] = { idct_SSE10, idct_SSE10_put, NULL },
    [IDCT_FAMILY_SSE12] = { idct_SSE12, idct_SSE12_put, NULL },
    [IDCT_FAMILY_STUDIO] = { NULL, idct_STUDIO_put, NULL },
};

av_cold void ff_idctdsp_init(IDCTDSPContext *c, AVCodecContext *avctx)
{
    int cpu = 0, wrap_add = 0, wrap_signed = 0;
    uint64_t family, layout;
#if ARCH_AARCH64
    if (have_neon(av_get_cpu_flags())) {
        cpu |= IDCT_CPU_NEON;
        wrap_add = 1;
    }
#elif ARCH_ARM
    int flags = av_get_cpu_flags();
    cpu |= IDCT_CPU_ARM;
    if (have_armv5te(flags))
        cpu |= IDCT_CPU_ARMV5TE;
    if (have_armv6(flags))
        cpu |= IDCT_CPU_ARMV6;
    if (have_neon(flags))
        cpu |= IDCT_CPU_NEON;
    wrap_add = !!(cpu & (IDCT_CPU_ARMV6 | IDCT_CPU_NEON));
#elif ARCH_X86_32 && HAVE_X86ASM
    if (EXTERNAL_SSE2(av_get_cpu_flags()))
        cpu |= IDCT_CPU_X86_32;
#elif ARCH_X86_64 && HAVE_X86ASM
    int flags = av_get_cpu_flags();
    if (EXTERNAL_SSE2(flags))
        cpu |= IDCT_CPU_X86 | IDCT_CPU_XVID_SSE;
    if (EXTERNAL_AVX(flags))
        cpu |= IDCT_CPU_X86;
#elif ARCH_PPC && HAVE_ALTIVEC
    if (PPC_ALTIVEC(av_get_cpu_flags()))
        cpu |= IDCT_CPU_ALTIVEC;
#elif ARCH_LOONGARCH
    if (have_lasx(av_get_cpu_flags())) {
        cpu |= IDCT_CPU_LASX;
        wrap_add = wrap_signed = 1;
    }
#elif ARCH_MIPS
    int flags = av_get_cpu_flags();
    if (have_mmi(flags)) {
        cpu |= IDCT_CPU_MMI;
        wrap_add = 1;
    }
    if (have_msa(flags)) {
        cpu |= IDCT_CPU_MSA;
        wrap_add = wrap_signed = 1;
    }
#elif ARCH_RISCV && HAVE_RVV
    if ((av_get_cpu_flags() & AV_CPU_FLAG_RVV_I64) && ff_rv_vlen_least(128))
        wrap_add = 1;
#endif
    av_assert0(vive_idct_select(avctx->bits_per_raw_sample, avctx->lowres, avctx->idct_algo,
                                c->mpeg4_studio_profile, avctx->codec_id == AV_CODEC_ID_MPEG4,
                                CONFIG_FAANIDCT, CONFIG_MPEG4_DECODER, cpu, !!(avctx->flags & AV_CODEC_FLAG_BITEXACT),
                                &family, &layout));
    c->idct = idct_callbacks[family].transform;
    c->idct_put = idct_callbacks[family].put;
    c->idct_add = idct_callbacks[family].add;
    c->perm_type = layout;
    c->put_pixels_clamped = ff_put_pixels_clamped_c;
    c->add_pixels_clamped = wrap_add ? idct_add_halfword : (cpu & IDCT_CPU_ARM) ? idct_arm_add : ff_add_pixels_clamped_c;
    c->put_signed_pixels_clamped = wrap_signed ? idct_signed_halfword : idct_signed_pixels;

    ff_init_scantable_permutation(c->idct_permutation, c->perm_type);
}
