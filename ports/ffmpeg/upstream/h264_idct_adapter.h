#include "config.h"
#include "h264_idct.h"

/* FFmpeg owns both live, disjoint allocations. The row-zero pointer can be
 * above the lowest-address row. FFmpeg supplies native-order coefficients and
 * pixels. The checked worker owns the transform, clipping and both writes. */
static void vive_idct(ViveH264IDCT *fn, uint8_t *dst, int16_t *block, int stride)
{
    const size_t pitch = stride < 0 ? -(int64_t)stride : stride;
    uint8_t *low = stride < 0 ? dst - 3 * pitch : dst;
    uint64_t written;
    av_assert0(fn(low, 3 * pitch + 4, (uint8_t *)block, 32,
                  (uint64_t)(int64_t)stride, &written));
}

static void vive_idct_add8(uint8_t *dst, int16_t *block, int stride)
{
    vive_idct(vive_h264_idct_add, dst, block, stride);
}

static void vive_idct_dc_add8(uint8_t *dst, int16_t *block, int stride)
{
    vive_idct(vive_h264_idct_dc_add, dst, block, stride);
}

/* FFmpeg owns the plane and native coefficient arrays. For negative stride
 * describe the allocation from its lowest row; the checked algorithm places
 * logical row zero and admits all offsets before writing. */
static void vive_block(uint8_t *dst, int16_t *block, int stride,
                       unsigned depth, unsigned side, unsigned mode)
{
    const size_t unit = 1 + (depth > 8);
    const size_t tail = (side - 1) * (stride < 0 ? -(int64_t)stride : stride);
    uint64_t samples;
    av_assert0(vive_h264_idct_block(stride < 0 ? dst - tail : dst, tail + side * unit,
                                    (uint8_t *)block, side * side * 2 * unit,
                                    (uint64_t)(int64_t)stride, depth, side, mode, &samples));
}

static void vive_group(uint8_t *dst, const int *offsets, int16_t *block, int stride,
                       const uint8_t *nnz, unsigned depth, unsigned kind)
{
    const size_t unit = 1 + (depth > 8);
    const unsigned shape = kind == 5 ? 3 : kind & 7;
    const size_t width = shape < 3 ? 16 : 8, height = shape == 3 ? 8 : 16;
    const size_t slots = shape < 3 ? 16 : shape == 4 ? 8 : 4;
    const size_t tail = (height - 1) * (stride < 0 ? -(int64_t)stride : stride);
    uint64_t samples;
    av_assert0(vive_h264_idct_group(stride < 0 ? dst - tail : dst, tail + width * unit,
                                    (uint8_t *)block, slots * 32 * unit,
                                    (const uint8_t *)offsets, (shape == 4 ? 12 : slots) * sizeof(*offsets),
                                    nnz, 40, (uint64_t)(int64_t)stride, depth, kind, &samples));
}

static void vive_chroma(uint8_t **dst, const int *offsets, int16_t *block, int stride,
                        const uint8_t *nnz, unsigned depth, unsigned kind)
{
    for (int plane = 1; plane <= 2; ++plane)
        vive_group(dst[plane - 1], offsets + 16 * plane,
                   block + 256 * plane * (1 + (depth > 8)), stride,
                   nnz + 40 * plane, depth, kind);
}

#define VIVE_LEAF(NAME, DEPTH, SIDE, DC)                                         \
static void NAME ## _ ## DEPTH(uint8_t *d, int16_t *b, int s)                    \
{ vive_block(d, b, s, DEPTH, SIDE, DC); }

#define VIVE_LUMA(NAME, DEPTH, KIND)                                              \
static void NAME ## _ ## DEPTH(uint8_t *d, const int *o, int16_t *b, int s,      \
                                const uint8_t *n)                                 \
{ vive_group(d, o, b, s, n, DEPTH, KIND); }

#define VIVE_CHROMA(NAME, DEPTH, KIND)                                            \
static void NAME ## _ ## DEPTH(uint8_t **d, const int *o, int16_t *b, int s,     \
                                const uint8_t *n)                                 \
{ vive_chroma(d, o, b, s, n, DEPTH, KIND); }

#define VIVE_DEQUANT(D)                                                        \
static void vive_luma_dc_ ## D(int16_t *out, int16_t *in, int qmul)             \
{                                                                              \
    const size_t coef = D > 8 ? 4 : 2;                                         \
    uint64_t count;                                                            \
    av_assert0(vive_h264_idct_luma_dc((uint8_t *)out, 241 * coef,              \
                                     (const uint8_t *)in, 16 * coef,            \
                                     D, (uint64_t)(int64_t)qmul, &count));      \
}                                                                              \
static void vive_chroma_dc2_ ## D(int16_t *b, int qmul)                         \
{                                                                              \
    uint64_t count;                                                            \
    av_assert0(vive_h264_idct_chroma_dc((uint8_t *)b, 49 * (D > 8 ? 4 : 2),    \
                                       D, 2, (uint64_t)(int64_t)qmul, &count)); \
}                                                                              \
static void vive_chroma_dc4_ ## D(int16_t *b, int qmul)                         \
{                                                                              \
    uint64_t count;                                                            \
    av_assert0(vive_h264_idct_chroma_dc((uint8_t *)b, 113 * (D > 8 ? 4 : 2),   \
                                       D, 4, (uint64_t)(int64_t)qmul, &count)); \
}

#define VIVE_DEPTH(D)                                          \
    VIVE_LEAF(vive_full4, D, 4, 0)                             \
    VIVE_LEAF(vive_dc4, D, 4, 1)                               \
    VIVE_LEAF(vive_full8, D, 8, 0)                             \
    VIVE_LEAF(vive_dc8, D, 8, 1)                               \
    VIVE_LEAF(vive_bypass4, D, 4, 2)                           \
    VIVE_LEAF(vive_bypass8, D, 8, 2)                           \
    VIVE_LUMA(vive_inter, D, 0)                                \
    VIVE_LUMA(vive_intra, D, 1)                                \
    VIVE_LUMA(vive_four8, D, 2)                                \
    VIVE_CHROMA(vive_420, D, 3)                                \
    VIVE_CHROMA(vive_422, D, 4)                                \
    VIVE_DEQUANT(D)
VIVE_DEPTH(8)
VIVE_DEPTH(9)
VIVE_DEPTH(10)
VIVE_DEPTH(12)
VIVE_DEPTH(14)

#if ARCH_X86
#include "libavcodec/h264idct.h"
VIVE_LEAF(vive_dc4_packed, 10, 4, 6)
VIVE_LEAF(vive_dc8_packed, 10, 8, 6)
VIVE_LUMA(vive_inter_wide, 10, 24)
VIVE_LUMA(vive_intra_wide, 10, 25)
VIVE_LUMA(vive_four8_wide, 10, 26)
VIVE_CHROMA(vive_420_wide, 10, 27)
VIVE_CHROMA(vive_422_wide, 10, 28)
#endif

#if ARCH_X86 && HAVE_SSE2_EXTERNAL
void ff_h264_idct8_add_8_sse2(uint8_t *, int16_t *, int);
void ff_h264_idct_add8_8_sse2(uint8_t **, const int *, int16_t *, int, const uint8_t *);
VIVE_LEAF(vive_full4_words, 8, 4, 3)
VIVE_LEAF(vive_full8_words, 8, 8, 3)
VIVE_LEAF(vive_dc4_words, 8, 4, 5)
VIVE_LUMA(vive_inter_words, 8, 16)
VIVE_LUMA(vive_intra_words, 8, 17)
VIVE_LUMA(vive_four8_words, 8, 18)
VIVE_CHROMA(vive_420_words, 8, 5)
#endif
#if ARCH_X86 && HAVE_MMXEXT_EXTERNAL
void ff_h264_idct8_dc_add_8_mmxext(uint8_t *, int16_t *, int);
VIVE_LEAF(vive_dc8_words, 8, 8, 5)
#endif
#if ARCH_X86 && HAVE_MMX_EXTERNAL
void ff_h264_idct_add8_422_8_mmx(uint8_t **, const int *, int16_t *, int, const uint8_t *);
VIVE_CHROMA(vive_422_words, 8, 20)
#endif

#if (ARCH_AARCH64 || ARCH_ARM) && HAVE_NEON
void ff_h264_idct_add_neon(uint8_t *, int16_t *, int);
VIVE_LEAF(vive_round4, 8, 4, 4)
VIVE_LEAF(vive_round8, 8, 8, 4)
VIVE_LUMA(vive_inter_round, 8, 8)
VIVE_LUMA(vive_intra_round, 8, 9)
VIVE_LUMA(vive_four8_round, 8, 10)
VIVE_CHROMA(vive_420_round, 8, 11)
#endif

#if CONFIG_LIBVIVE_AVC_PIXEL_DSP && CONFIG_LIBVIVE_H264_IDCT
#if ARCH_X86
#include "libavutil/x86/cpu.h"
#elif ARCH_ARM
#include "libavutil/arm/cpu.h"
#elif ARCH_AARCH64
#include "libavutil/aarch64/cpu.h"
#endif
#endif

static void vive_h264dsp_idct_init(H264DSPContext *c, int depth, int chroma)
{
#if CONFIG_LIBVIVE_AVC_PIXEL_DSP && CONFIG_LIBVIVE_H264_IDCT
    /* The same configure and CPU predicates that select native arithmetic
     * in FFmpeg 8.1.1, including av_force_cpu_flags overrides. */
#if ARCH_X86
    const int flags = av_get_cpu_flags();
    const int avx = HAVE_X86ASM && EXTERNAL_AVX(flags);
    const int sse2 = HAVE_X86ASM && EXTERNAL_SSE2(flags);
    const int mmxext = HAVE_X86ASM && EXTERNAL_MMXEXT(flags);
    const int packed10_groups = depth == 10 && (sse2 || avx);
    const int packed10_four8 = packed10_groups;
    const int packed10_dc4 = depth == 10 && (mmxext || avx);
    const int packed10_dc8 = packed10_groups;
    const int full_dc4 = depth == 10 && avx;
#if HAVE_SSE2_EXTERNAL
    const int packed_luma = depth == 8 && sse2;
    const int paired_words = packed_luma && chroma <= 1;
#endif
#if HAVE_MMXEXT_EXTERNAL
    const int packed_dc8 = depth == 8 && mmxext;
#endif
#if HAVE_MMX_EXTERNAL
    const int packed_422 = depth == 8 && chroma > 1 && HAVE_X86ASM && EXTERNAL_MMX(flags);
#endif
#elif (ARCH_AARCH64 || ARCH_ARM) && HAVE_NEON
    const int rounded_words = depth == 8 && have_neon(av_get_cpu_flags());
#endif
#else
#if ARCH_X86
    const int packed10_groups = depth == 10 && c->idct_add16 && c->idct_add16 != ff_h264_idct_add16_10_c;
    const int packed10_four8 = depth == 10 && c->idct8_add4 && c->idct8_add4 != ff_h264_idct8_add4_10_c;
    const int packed10_dc4 = depth == 10 && c->idct_dc_add && c->idct_dc_add != ff_h264_idct_dc_add_10_c;
    const int packed10_dc8 = depth == 10 && c->idct8_dc_add && c->idct8_dc_add != ff_h264_idct8_dc_add_10_c;
    const int full_dc4 = c->idct_dc_add == c->idct_add;
#endif
#if ARCH_X86 && HAVE_SSE2_EXTERNAL
    const int packed_luma = c->idct8_add == ff_h264_idct8_add_8_sse2;
    const int paired_words = c->idct_add8 == ff_h264_idct_add8_8_sse2;
#endif
#if ARCH_X86 && HAVE_MMXEXT_EXTERNAL
    const int packed_dc8 = c->idct8_dc_add == ff_h264_idct8_dc_add_8_mmxext;
#endif
#if ARCH_X86 && HAVE_MMX_EXTERNAL
    const int packed_422 = c->idct_add8 == ff_h264_idct_add8_422_8_mmx;
#endif
#if (ARCH_AARCH64 || ARCH_ARM) && HAVE_NEON
    const int rounded_words = c->idct_add == ff_h264_idct_add_neon;
#endif
#endif
#define INSTALL(D)                                                          \
    case D:                                                                 \
        c->idct_add = D == 8 ? vive_idct_add8 : vive_full4_ ## D;           \
        c->idct_dc_add = D == 8 ? vive_idct_dc_add8 : vive_dc4_ ## D;       \
        c->idct8_add = vive_full8_ ## D;                                    \
        c->idct8_dc_add = vive_dc8_ ## D;                                   \
        c->add_pixels4_clear = vive_bypass4_ ## D;                          \
        c->add_pixels8_clear = vive_bypass8_ ## D;                          \
        c->idct_add16 = vive_inter_ ## D;                                   \
        c->idct_add16intra = vive_intra_ ## D;                              \
        c->idct8_add4 = vive_four8_ ## D;                                   \
        c->idct_add8 = chroma <= 1 ? vive_420_ ## D : vive_422_ ## D;      \
        c->luma_dc_dequant_idct = vive_luma_dc_ ## D;                        \
        c->chroma_dc_dequant_idct = chroma <= 1 ? vive_chroma_dc2_ ## D     \
                                                : vive_chroma_dc4_ ## D;    \
        break
    switch (depth) {
        INSTALL(8);
        INSTALL(9);
        INSTALL(10);
        INSTALL(12);
        INSTALL(14);
    }
#if ARCH_X86
    if (packed10_groups) {
        c->idct_add16 = vive_inter_wide_10;
        c->idct_add16intra = vive_intra_wide_10;
        c->idct_add8 = chroma <= 1 ? vive_420_wide_10 : vive_422_wide_10;
    }
    if (packed10_four8) c->idct8_add4 = vive_four8_wide_10;
    if (packed10_dc4) c->idct_dc_add = full_dc4 ? vive_full4_10 : vive_dc4_packed_10;
    if (packed10_dc8) c->idct8_dc_add = vive_dc8_packed_10;
#endif
#if ARCH_X86 && HAVE_SSE2_EXTERNAL
    if (packed_luma) {
        c->idct_add = vive_full4_words_8;
        c->idct8_add = vive_full8_words_8;
        c->idct_dc_add = vive_dc4_words_8;
        c->idct_add16 = vive_inter_words_8;
        c->idct_add16intra = vive_intra_words_8;
        c->idct8_add4 = vive_four8_words_8;
    }
    if (paired_words)
        c->idct_add8 = vive_420_words_8;
#endif
#if ARCH_X86 && HAVE_MMXEXT_EXTERNAL
    if (packed_dc8)
        c->idct8_dc_add = vive_dc8_words_8;
#endif
#if ARCH_X86 && HAVE_MMX_EXTERNAL
    if (packed_422)
        c->idct_add8 = vive_422_words_8;
#endif
#if (ARCH_AARCH64 || ARCH_ARM) && HAVE_NEON
    if (rounded_words) {
        c->idct_add = vive_round4_8;
        c->idct8_add = vive_round8_8;
        c->idct_add16 = vive_inter_round_8;
        c->idct_add16intra = vive_intra_round_8;
        c->idct8_add4 = vive_four8_round_8;
        if (chroma <= 1)
            c->idct_add8 = vive_420_round_8;
    }
#endif
#undef INSTALL
}
#undef VIVE_DEPTH
#undef VIVE_DEQUANT
#undef VIVE_CHROMA
#undef VIVE_LUMA
#undef VIVE_LEAF
