/* Compare the installed checked callbacks to FFmpeg's portable C functions.
 * Padded, negative and overlapping row strides use exact heap allocations. */
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/h264dsp.h"
#include "libavcodec/h264idct.h"
#include "libavutil/avassert.h"
#include "h264_idct_adapter.h"

/* The bypass helpers have internal linkage in upstream h264dsp.c. Instantiate
 * those same two pinned kernels so the test can call the portable C directly. */
#define BIT_DEPTH 8
#include "libavcodec/h264addpx_template.c"
#undef BIT_DEPTH
#define BIT_DEPTH 16
#include "libavcodec/h264addpx_template.c"
#undef BIT_DEPTH

static uint32_t state = 264;
static uint32_t sample(void)
{
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

static H264DSPContext stock(int depth, int chroma)
{
    H264DSPContext c = { 0 };
#define STOCK(D) case D:                                                      \
    c.idct_add = ff_h264_idct_add_ ## D ## _c;                                \
    c.idct_dc_add = ff_h264_idct_dc_add_ ## D ## _c;                          \
    c.idct8_add = ff_h264_idct8_add_ ## D ## _c;                              \
    c.idct8_dc_add = ff_h264_idct8_dc_add_ ## D ## _c;                        \
    c.idct_add16 = ff_h264_idct_add16_ ## D ## _c;                            \
    c.idct_add16intra = ff_h264_idct_add16intra_ ## D ## _c;                  \
    c.idct8_add4 = ff_h264_idct8_add4_ ## D ## _c;                            \
    c.idct_add8 = chroma <= 1 ? ff_h264_idct_add8_ ## D ## _c                 \
                              : ff_h264_idct_add8_422_ ## D ## _c;            \
    break
    switch (depth) { STOCK(8); STOCK(9); STOCK(10); STOCK(12); STOCK(14); }
#undef STOCK
    c.add_pixels4_clear = depth == 8 ? ff_h264_add_pixels4_8_c : ff_h264_add_pixels4_16_c;
    c.add_pixels8_clear = depth == 8 ? ff_h264_add_pixels8_8_c : ff_h264_add_pixels8_16_c;
    c.luma_dc_dequant_idct = depth == 8 ? ff_h264_luma_dc_dequant_idct_8_c : ff_h264_luma_dc_dequant_idct_16_c;
    if (chroma <= 1)
        c.chroma_dc_dequant_idct = depth == 8 ? ff_h264_chroma_dc_dequant_idct_8_c : ff_h264_chroma_dc_dequant_idct_16_c;
    else
        c.chroma_dc_dequant_idct = depth == 8 ? ff_h264_chroma422_dc_dequant_idct_8_c : ff_h264_chroma422_dc_dequant_idct_16_c;
    return c;
}

static void fill_pixels(uint8_t *p, size_t n, int depth)
{
    const int unit = 1 + (depth > 8);
    for (size_t i = 0; i < n; i += unit) {
        unsigned v = sample() & ((1U << depth) - 1);
        if (unit == 2) {
            uint16_t pixel = v;
            memcpy(p + i, &pixel, sizeof(pixel));
        } else {
            p[i] = v;
        }
    }
}

static void fill_coeff(uint8_t *p, size_t n, int unit)
{
    for (size_t i = 0; i < n; i += unit * 2) {
        int32_t v = (int32_t)(sample() & 0x3ffffff) - 0x2000000;
        if (unit == 1) {
            int16_t w = (int16_t)v;
            memcpy(p + i, &w, sizeof(w));
        } else {
            memcpy(p + i, &v, sizeof(v));
        }
    }
}

static void leaf(H264DSPContext *c, H264DSPContext *v, int depth, int side, int mode, int stride)
{
    const int unit = 1 + (depth > 8), coeffs = side * side * 2 * unit;
    const size_t rows = (side - 1) * (size_t)abs(stride), n = rows + side * unit;
    const size_t origin = stride < 0 ? rows : 0;
    uint8_t *p = malloc(n), *q = malloc(n);
    int16_t *a = malloc(coeffs), *b = malloc(coeffs);
    fill_pixels(p, n, depth); memcpy(q, p, n);
    fill_coeff((uint8_t *)a, coeffs, unit); memcpy(b, a, coeffs);
#define LEAF(C) (side == 8 ? (mode == 2 ? (C)->add_pixels8_clear : mode ? (C)->idct8_dc_add : (C)->idct8_add) \
                           : (mode == 2 ? (C)->add_pixels4_clear : mode ? (C)->idct_dc_add : (C)->idct_add))
    LEAF(c)(p + origin, a, stride);
    LEAF(v)(q + origin, b, stride);
#undef LEAF
    av_assert0(!memcmp(p, q, n) && !memcmp(a, b, coeffs));
    free(b); free(a); free(q); free(p);
}

/* Offset generation is the same spatial tiling used in h264_slice.c. Random
 * NNZ and independently zeroed DCs exercise skips, DC-only and full leaves. */
static void grouped(H264DSPContext *c, H264DSPContext *v, int depth, int kind, int stride)
{
    const int unit = 1 + (depth > 8), h = kind == 3 ? 8 : 16, w = kind < 3 ? 16 : 8;
    const size_t rows = (h - 1) * (size_t)abs(stride), n = rows + w * unit;
    const size_t origin = stride < 0 ? rows : 0, coeffs = 48 * 32 * unit;
    uint8_t *p[2], *q[2], *orig[2], *changed[2], nnz[120];
    int offsets[48];
    int16_t *a = malloc(coeffs), *b = malloc(coeffs);
    fill_coeff((uint8_t *)a, coeffs, unit);
    for (int i = 0; i < 48; ++i) {
        int k = i & 15;
        int x = (k & 1) + ((k >> 1) & 2), y = ((k >> 1) & 1) + ((k >> 2) & 2);
        offsets[i] = 4 * x * unit + 4 * y * stride;
        if ((sample() & 3) == 0)
            memset((uint8_t *)a + i * 32 * unit, 0, 2 * unit);
    }
    memcpy(b, a, coeffs);
    for (size_t i = 0; i < sizeof(nnz); ++i)
        nnz[i] = sample() % 4;
    for (int j = 0; j < 2; ++j) {
        orig[j] = malloc(n); changed[j] = malloc(n);
        fill_pixels(orig[j], n, depth); memcpy(changed[j], orig[j], n);
        p[j] = orig[j] + origin; q[j] = changed[j] + origin;
    }
    if (kind < 3) {
#define LUMA(C) (kind == 2 ? (C)->idct8_add4 : kind == 1 ? (C)->idct_add16intra : (C)->idct_add16)
        LUMA(c)(p[0], offsets, a, stride, nnz);
        LUMA(v)(q[0], offsets, b, stride, nnz);
#undef LUMA
    } else {
        c->idct_add8(p, offsets, a, stride, nnz);
        v->idct_add8(q, offsets, b, stride, nnz);
    }
    av_assert0(!memcmp(a, b, coeffs));
    for (int j = 0; j < 2; ++j) {
        av_assert0(!memcmp(orig[j], changed[j], n));
        free(orig[j]); free(changed[j]);
    }
    free(b); free(a);
}

static void dequant(H264DSPContext *c, H264DSPContext *v, int depth, int chroma, int qmul)
{
    const size_t coef = depth == 8 ? 2 : 4;
    const size_t n = (chroma == 0 ? 241 : chroma == 1 ? 49 : 113) * coef;
    int16_t *actual = malloc(n), *expected = malloc(n);
    fill_coeff((uint8_t *)actual, n, coef / 2);
    memcpy(expected, actual, n);
    if (chroma) {
        c->chroma_dc_dequant_idct(expected, qmul);
        v->chroma_dc_dequant_idct(actual, qmul);
    } else {
        int16_t *src = malloc(16 * coef), *saved = malloc(16 * coef);
        fill_coeff((uint8_t *)src, 16 * coef, coef / 2);
        memcpy(saved, src, 16 * coef);
        c->luma_dc_dequant_idct(expected, src, qmul);
        v->luma_dc_dequant_idct(actual, saved, qmul);
        av_assert0(!memcmp(src, saved, 16 * coef));
        free(src); free(saved);
    }
    av_assert0(!memcmp(actual, expected, n));
    free(actual); free(expected);
}

/* Short views, an invalid last block offset and a mutable alias must refuse
 * before even the first valid block changes. The scalar output stays vacant. */
static int refusal_cases(void)
{
    uint8_t p[256], b[512], before_p[256], before_b[512], nnz[40];
    int offsets[16] = {0};
    uint64_t out = 0xfeed;
    fill_pixels(p, sizeof(p), 8);
    fill_coeff(b, sizeof(b), 1);
    memcpy(before_p, p, sizeof(p));
    memcpy(before_b, b, sizeof(b));
    memset(nnz, 2, sizeof(nnz));
#define REFUSED(EXPR) do {                                                \
    av_assert0(!(EXPR) && out == 0xfeed && !memcmp(p, before_p, sizeof(p)) \
               && !memcmp(b, before_b, sizeof(b)));                       \
} while (0)
    REFUSED(vive_h264_idct_block(p, 63, b, 128, 8, 8, 8, 0, &out));
    REFUSED(vive_h264_idct_block(p, 64, b, 127, 8, 8, 8, 1, &out));
    REFUSED(vive_h264_idct_block(p, sizeof(p), b, sizeof(b), 15, 10, 8, 0, &out));
    REFUSED(vive_h264_idct_block(p, sizeof(p), b, sizeof(b), 8, 11, 8, 0, &out));
    REFUSED(vive_h264_idct_block(p, sizeof(p), b, sizeof(b), INT64_MIN, 8, 8, 0, &out));
    REFUSED(vive_h264_idct_block(p, 64, p, 128, 8, 8, 8, 0, &out));
    REFUSED(vive_h264_idct_block(p, 63, b, 128, 8, 8, 8, 2, &out));
#define GROUP(N, M, O, C) vive_h264_idct_group(p, (N), b, (M), (const uint8_t *)offsets, (O), \
                                                nnz, (C), 16, 8, 0, &out)
    offsets[15] = 256;
    REFUSED(GROUP(256, 512, 64, 40));
    offsets[15] = -1;
    REFUSED(GROUP(256, 512, 64, 40));
    offsets[15] = 0;
    REFUSED(GROUP(255, 512, 64, 40));
    REFUSED(GROUP(256, 511, 64, 40));
    REFUSED(GROUP(256, 512, 63, 40));
    REFUSED(GROUP(256, 512, 64, 39));
#undef GROUP
#undef REFUSED
    av_assert0(!vive_h264_idct_luma_dc(b, 481, p, 32, 8, 512, &out));
    av_assert0(!vive_h264_idct_luma_dc(b, 482, p, 31, 8, 512, &out));
    av_assert0(!vive_h264_idct_luma_dc(b, 482, b, 32, 8, 512, &out));
    av_assert0(!vive_h264_idct_chroma_dc(b, 225, 8, 4, 512, &out));
    av_assert0(!vive_h264_idct_chroma_dc(b, 512, 8, 3, 512, &out));
    av_assert0(out == 0xfeed && !memcmp(p, before_p, sizeof(p)) && !memcmp(b, before_b, sizeof(b)));
    return 18;
}

/* Full-range coefficients and independently populated NNZ entries distinguish
 * signed-word transforms and adjacent-block scheduling from the scalar table. */
static int installed_word_cases(int depth)
{
    H264DSPContext hw = {0};
    ff_h264dsp_init(&hw, depth, 1);
#if (ARCH_AARCH64 || ARCH_ARM) && HAVE_NEON
    if (depth != 8 || hw.idct_add != ff_h264_idct_add_neon) return 0;
#elif ARCH_X86 && HAVE_SSE2_EXTERNAL
    if (depth == 8 && hw.idct8_add != ff_h264_idct8_add_8_sse2) return 0;
    if (depth == 10 && hw.idct_add16 == ff_h264_idct_add16_10_c) return 0;
#else
    return 0;
#endif
    const int strides[] = {-43, -16, 16, 43};
#if ARCH_X86_64
    /* The x86-64 grouped assembly zero-extends its 32-bit block offsets. */
    const int group_strides[] = {16, 24, 32, 43};
#else
    const int *group_strides = strides;
#endif
    int cases = 0;
    for (int fmt = 1; fmt <= 2; ++fmt) {
        ff_h264dsp_init(&hw, depth, fmt);
        H264DSPContext checked = hw;
        vive_h264dsp_idct_init(&checked, depth, fmt);
        for (unsigned k = 0; k < FF_ARRAY_ELEMS(strides); k++) {
            /* Aligned 16-bit pixels are part of x86's high-depth DSP ABI. */
            int leaf_pitch = depth == 8 ? strides[k] : ((int)k + 1) * 16;
            int group_pitch = depth == 8 ? group_strides[k] : ((int)k + 1) * 32;
            for (int round = 0; round < 128; round++) {
                if (fmt == 1) {
                    for (int side = 4; side <= 8; side *= 2)
                        for (int mode = 0; mode <= 1; mode++) {
                            leaf(&hw, &checked, depth, side, mode, leaf_pitch);
                            cases++;
                        }
                    for (int kind = 0; kind < 3; kind++) {
                        grouped(&hw, &checked, depth, kind, group_pitch);
                        cases++;
                    }
                }
                grouped(&hw, &checked, depth, 2 + fmt, group_pitch);
                cases++;
            }
        }
    }
    return cases;
}

int main(void)
{
    const int depths[] = {8, 9, 10, 12, 14}, strides[] = {-31, -8, -3, 0, 1, 8, 16, 37};
    int leaves = 0, groups = 0, dc_blocks = 0;
    for (int di = 0; di < 5; ++di) {
        int d = depths[di], unit = 1 + (d > 8);
        for (int fmt = 1; fmt <= 2; ++fmt) {
            H264DSPContext c = stock(d, fmt), v = { 0 };
            vive_h264dsp_idct_init(&v, d, fmt);
            for (int j = 0; j < 192; ++j) {
                int qmul = j ? (int)(sample() & 0xfffff) : 0;
                if (fmt == 1) {
                    dequant(&c, &v, d, 0, qmul);
                    ++dc_blocks;
                }
                dequant(&c, &v, d, fmt, qmul);
                ++dc_blocks;
            }
            for (int j = 0; j < 8; ++j) {
                int stride = strides[j] * unit;
                for (int r = 0; r < 24; ++r) {
                    if (fmt == 1) {
                        for (int side = 4; side <= 8; side += 4)
                            for (int mode = 0; mode < 3; ++mode) {
                                leaf(&c, &v, d, side, mode, stride);
                                ++leaves;
                            }
                        for (int k = 0; k < 3; ++k) {
                            grouped(&c, &v, d, k, stride);
                            ++groups;
                        }
                    }
                    grouped(&c, &v, d, 2 + fmt, stride);
                    ++groups;
                }
            }
        }
    }
    int installed = installed_word_cases(8) + installed_word_cases(10);
    if (installed) printf("%d installed signed-word transform comparisons\n", installed);
    printf("%d leaf, %d grouped and %d DC dequant comparisons, %d untouched refusals\n",
           leaves, groups, dc_blocks, refusal_cases());
}
