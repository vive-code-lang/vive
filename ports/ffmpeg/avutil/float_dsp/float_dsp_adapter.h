/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/avconfig.h"
#include "libavutil/cpu.h"
#include "libavutil/float_dsp.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"
#include "vive_float_dsp.h"
#include "overlap_view.h"

#include "float_dsp_features.h"

enum { DSP_MUL, DSP_SCALE, DSP_MAC, DSP_MUL_ADD, DSP_REVERSE };
#define LOAN(v) (v).prefix, (v).before, (v).suffix, (v).after, (v).middle

static void fdsp_map(ViveDSPMap *worker, void *dst, size_t n,
                     const void *a, const void *b, const void *c,
                     uint64_t scale, unsigned op, unsigned arithmetic)
{
    FFViveOverlapView x = ff_vive_overlap_view(a, n, dst, n);
    FFViveOverlapView y = ff_vive_overlap_view(b, b ? n : 0, dst, n);
    FFViveOverlapView z = ff_vive_overlap_view(c, c ? n : 0, dst, n);
    _Alignas(16) uint8_t lane[128];
    av_assert0(worker(dst, n, LOAN(x), LOAN(y), LOAN(z), lane, sizeof(lane), scale, op, arithmetic, AV_HAVE_BIGENDIAN));
}

#define VECTOR(name, type, worker, math) \
static void name(type *d, const type *a, const type *b, int n) \
{ fdsp_map(worker, d, n * sizeof(*d), a, b, NULL, 0, DSP_MUL, math); }
VECTOR(fdsp_fmul, float, vive_fdsp_map_f32, FF_VIVE_FLOAT_NATIVE)
VECTOR(fdsp_dmul, double, vive_fdsp_map_f64, FF_VIVE_FLOAT_NATIVE)
VECTOR(fdsp_vfp_vmmul, float, vive_fdsp_map_f32, FF_VIVE_FLOAT_SHORT_VFP)
VECTOR(fdsp_armmul, float, vive_fdsp_map_f32, FF_VIVE_FLOAT_ARM_NEON)
VECTOR(fdsp_altivecmul, float, vive_fdsp_map_f32, FF_VIVE_FLOAT_ALTIVEC)
VECTOR(fdsp_sse_fmul, float, vive_fdsp_map_f32, FF_VIVE_FLOAT_SSE)
VECTOR(fdsp_sse_dmul, double, vive_fdsp_map_f64, FF_VIVE_FLOAT_SSE)
VECTOR(fdsp_neon_fmul, float, vive_fdsp_map_f32, FF_VIVE_FLOAT_FUSED)
#undef VECTOR

#define SCALAR(name, type, worker, word, op, math) \
static void name(type *d, const type *a, type s, int n) \
{ fdsp_map(worker, d, n * sizeof(*d), a, NULL, NULL, word(s), op, math); }
SCALAR(fdsp_fscale, float, vive_fdsp_map_f32, av_float2int, DSP_SCALE, FF_VIVE_FLOAT_NATIVE)
SCALAR(fdsp_dscale, double, vive_fdsp_map_f64, av_double2int, DSP_SCALE, FF_VIVE_FLOAT_NATIVE)
SCALAR(fdsp_armscale, float, vive_fdsp_map_f32, av_float2int, DSP_SCALE, FF_VIVE_FLOAT_ARM_NEON)
SCALAR(fdsp_neon_fscale, float, vive_fdsp_map_f32, av_float2int, DSP_SCALE, FF_VIVE_FLOAT_FUSED)
SCALAR(fdsp_neon_dscale, double, vive_fdsp_map_f64, av_double2int, DSP_SCALE, FF_VIVE_FLOAT_FUSED)
SCALAR(fdsp_fmac_native, float, vive_fdsp_map_f32, av_float2int, DSP_MAC, FF_VIVE_FLOAT_NATIVE)
SCALAR(fdsp_dmac_native, double, vive_fdsp_map_f64, av_double2int, DSP_MAC, FF_VIVE_FLOAT_NATIVE)
SCALAR(fdsp_fmac_split, float, vive_fdsp_map_f32, av_float2int, DSP_MAC, FF_VIVE_FLOAT_SSE)
SCALAR(fdsp_dmac_split, double, vive_fdsp_map_f64, av_double2int, DSP_MAC, FF_VIVE_FLOAT_SSE)
SCALAR(fdsp_fmac_avx, float, vive_fdsp_map_f32, av_float2int, DSP_MAC, FF_VIVE_FLOAT_AVX)
SCALAR(fdsp_dmac_avx, double, vive_fdsp_map_f64, av_double2int, DSP_MAC, FF_VIVE_FLOAT_AVX)
SCALAR(fdsp_fmac_fma3, float, vive_fdsp_map_f32, av_float2int, DSP_MAC, FF_VIVE_FLOAT_FMA3)
SCALAR(fdsp_dmac_fma3, double, vive_fdsp_map_f64, av_double2int, DSP_MAC, FF_VIVE_FLOAT_FMA3)
SCALAR(fdsp_fmac_fused, float, vive_fdsp_map_f32, av_float2int, DSP_MAC, FF_VIVE_FLOAT_FUSED)
SCALAR(fdsp_dmac_fused, double, vive_fdsp_map_f64, av_double2int, DSP_MAC, FF_VIVE_FLOAT_FUSED)
SCALAR(fdsp_fmac_arm, float, vive_fdsp_map_f32, av_float2int, DSP_MAC, FF_VIVE_FLOAT_ARM_NEON)
SCALAR(fdsp_dscale_avx, double, vive_fdsp_map_f64, av_double2int, DSP_SCALE, FF_VIVE_FLOAT_AVX)
#undef SCALAR

#define ADD(name, math) \
static void name(float *d, const float *a, const float *b, const float *c, int n) \
{ fdsp_map(vive_fdsp_map_f32, d, n * sizeof(*d), a, b, c, 0, DSP_MUL_ADD, math); }
ADD(fdsp_add_native, FF_VIVE_FLOAT_NATIVE)
ADD(fdsp_add_split, FF_VIVE_FLOAT_SSE)
ADD(fdsp_add_avx, FF_VIVE_FLOAT_AVX)
ADD(fdsp_add_fma3, FF_VIVE_FLOAT_FMA3)
ADD(fdsp_add_fused, FF_VIVE_FLOAT_FUSED)
ADD(fdsp_add_arm, FF_VIVE_FLOAT_ARM_NEON)
ADD(fdsp_add_altivec, FF_VIVE_FLOAT_ALTIVEC)
ADD(fdsp_add_vsx, FF_VIVE_FLOAT_VSX)
#undef ADD

static void fdsp_pairs_staged(uint8_t *staging, size_t capacity, float *d, const float *a, const float *b, const float *w,
                       int n, unsigned profile, unsigned group, unsigned ahead, unsigned descending)
{
    size_t bytes = n * sizeof(*d);
    size_t size = w ? 2 * bytes : bytes;
    FFViveOverlapView x = ff_vive_overlap_view((const uint8_t *)a, bytes, (uint8_t *)d, size);
    FFViveOverlapView y = ff_vive_overlap_view((const uint8_t *)b, bytes, (uint8_t *)d, size);
    FFViveOverlapView z = ff_vive_overlap_view((const uint8_t *)w, w ? size : 0, (uint8_t *)d, size);
    _Alignas(16) uint8_t lane[128];
    av_assert0(vive_fdsp_pairs((uint8_t *)d, size, LOAN(x), LOAN(y), LOAN(z),
                              staging, capacity, lane, sizeof(lane), w != NULL, profile, group, ahead,
                              descending, AV_HAVE_BIGENDIAN));
}
static void fdsp_pairs(float *d, const float *a, const float *b, const float *w,
                       int n, unsigned profile, unsigned group, unsigned ahead, unsigned descending)
{
#if ARCH_RISCV && HAVE_RVV
    if (!group && n) {
        uint64_t lanes;
        av_assert0(vive_dsp_rvv_chunk(n, &lanes));
        /* Two results per lane and two staging banks. The first strip is
         * at least as wide as any later strip for this vector length. */
        uint8_t staging[4 * sizeof(float) * lanes];
        fdsp_pairs_staged(staging, sizeof(staging), d, a, b, w, n, profile, 0, 0, 0);
        return;
    }
#endif
    uint8_t staging[4 * 16 * sizeof(float)];
    fdsp_pairs_staged(staging, sizeof(staging), d, a, b, w, n, profile, group, ahead, descending);
}
#undef LOAN

#define WINDOW(tag, profile, group, ahead) \
static void fdsp_window_##tag(float *d, const float *a, const float *b, const float *w, int n) \
{ fdsp_pairs(d, a, b, w, n, profile, group, ahead, 0); }
WINDOW(native, FF_VIVE_FLOAT_NATIVE, 4, 0)
WINDOW(split, FF_VIVE_FLOAT_SSE, 16, 0)
WINDOW(fused, FF_VIVE_FLOAT_FUSED, 16, 1)
WINDOW(rvv, FF_VIVE_FLOAT_FUSED, 0, 0)
WINDOW(arm, FF_VIVE_FLOAT_ARM_NEON, 16, 1)
WINDOW(vfp_vm, FF_VIVE_FLOAT_SHORT_VFP, 16, 1)
WINDOW(mips, FF_VIVE_FLOAT_NATIVE, 16, 0)
WINDOW(altivec, FF_VIVE_FLOAT_ALTIVEC, 16, 0)
#undef WINDOW

#define REVERSE(tag, arithmetic, group, ahead, descending) \
static void fdsp_reverse_##tag(float *d, const float *a, const float *b, int n) \
{ fdsp_pairs(d, a, b, NULL, n, arithmetic, group, ahead, descending); }
REVERSE(native, FF_VIVE_FLOAT_NATIVE, 4, 0, 0)
REVERSE(sse, FF_VIVE_FLOAT_SSE, 32, 0, 1)
REVERSE(avx, FF_VIVE_FLOAT_AVX, 64, 0, 1)
REVERSE(neon, FF_VIVE_FLOAT_FUSED, 32, 1, 0)
REVERSE(rvv, FF_VIVE_FLOAT_FUSED, 0, 0, 0)
REVERSE(vfp, FF_VIVE_FLOAT_ARM_VFP, 32, 1, 0)
REVERSE(arm, FF_VIVE_FLOAT_ARM_NEON, 32, 1, 0)
REVERSE(altivec, FF_VIVE_FLOAT_ALTIVEC, 32, 0, 0)
#undef REVERSE

#define BUTTERFLIES(tag, profile) \
static void fdsp_butterflies_##tag(float *restrict a, float *restrict b, int n) \
{ \
    size_t size = n * sizeof(*a); \
    av_assert0(vive_fdsp_butterflies((uint8_t *)a, size, (uint8_t *)b, size, profile, AV_HAVE_BIGENDIAN)); \
}
BUTTERFLIES(native, FF_VIVE_FLOAT_NATIVE)
BUTTERFLIES(arm, FF_VIVE_FLOAT_ARM_NEON)
BUTTERFLIES(vfp_vm, FF_VIVE_FLOAT_SHORT_VFP)
#undef BUTTERFLIES

static uint64_t fdsp_dot(const void *a, const void *b, size_t n, size_t width, unsigned profile)
{
    size_t bytes = n * width;
    uint64_t result;
    av_assert0(vive_dsp_dot_bits(a, bytes, b, bytes, n, AV_HAVE_BIGENDIAN, profile, width, &result));
    return result;
}

double ff_scalarproduct_double_c(const double *a, const double *b, size_t n)
{
    return av_int2double(fdsp_dot(a, b, n, sizeof(*a), 0));
}

#define DOT(name, type, count, unpack, profile) \
static type fdsp_dot_##name(const type *a, const type *b, count n) \
{ return unpack(fdsp_dot(a, b, n, sizeof(*a), profile)); }
DOT(sse, float, int, av_int2float, 1)
DOT(neon, float, int, av_int2float, 2)
DOT(arm, float, int, av_int2float, 5)
DOT(fma3, float, int, av_int2float, 3)
DOT(sse2, double, size_t, av_int2double, 1)
DOT(avx, double, size_t, av_int2double, 2)
DOT(rvv_f32, float, int, av_int2float, 8)
DOT(rvv_f64, double, size_t, av_int2double, 8)
#undef DOT

enum { NATIVE, NEON64, SSE, SSE2, AVX, FMA3, RVV, VFP32, NEON32, MIPS_FPU, ALTIVEC, VSX, VFP_VM };

/* Replacing a callback also preserves the reduction or load order selected by
 * the original CPU dispatcher. Omitted fields retain the portable entry. */
static const AVFloatDSPContext implementations[] = {
    [NATIVE] = {
        .vector_fmul = fdsp_fmul, .vector_dmul = fdsp_dmul,
        .vector_fmac_scalar = fdsp_fmac_native, .vector_dmac_scalar = fdsp_dmac_native,
        .vector_fmul_scalar = fdsp_fscale, .vector_dmul_scalar = fdsp_dscale,
        .vector_fmul_window = fdsp_window_native, .vector_fmul_add = fdsp_add_native,
        .vector_fmul_reverse = fdsp_reverse_native, .butterflies_float = fdsp_butterflies_native,
        .scalarproduct_float = ff_scalarproduct_float_c, .scalarproduct_double = ff_scalarproduct_double_c,
    },
    [NEON64] = {
        .vector_fmul = fdsp_neon_fmul, .vector_fmul_scalar = fdsp_neon_fscale, .vector_dmul_scalar = fdsp_neon_dscale,
        .vector_fmac_scalar = fdsp_fmac_fused, .vector_fmul_add = fdsp_add_fused,
        .vector_fmul_window = fdsp_window_fused, .vector_fmul_reverse = fdsp_reverse_neon,
        .scalarproduct_float = fdsp_dot_neon,
    },
    [SSE] = {
        .vector_fmul = fdsp_sse_fmul,
        .vector_fmac_scalar = fdsp_fmac_split, .vector_fmul_add = fdsp_add_split,
        .vector_fmul_window = fdsp_window_split, .vector_fmul_reverse = fdsp_reverse_sse,
        .scalarproduct_float = fdsp_dot_sse,
    },
    [SSE2] = {
        .vector_dmul = fdsp_sse_dmul,
        .vector_dmac_scalar = fdsp_dmac_split, .scalarproduct_double = fdsp_dot_sse2,
    },
    [AVX] = {
        .vector_fmul = fdsp_sse_fmul, .vector_dmul = fdsp_sse_dmul,
        .vector_fmac_scalar = fdsp_fmac_avx, .vector_dmac_scalar = fdsp_dmac_avx,
        .vector_dmul_scalar = fdsp_dscale_avx, .vector_fmul_add = fdsp_add_avx,
        .vector_fmul_reverse = fdsp_reverse_avx, .scalarproduct_double = fdsp_dot_avx,
    },
    [FMA3] = {
        .vector_fmac_scalar = fdsp_fmac_fma3, .vector_dmac_scalar = fdsp_dmac_fma3,
        .vector_fmul_add = fdsp_add_fma3, .scalarproduct_float = fdsp_dot_fma3,
    },
    [RVV] = {
        .vector_fmac_scalar = fdsp_fmac_fused, .vector_dmac_scalar = fdsp_dmac_fused,
        .vector_fmul_add = fdsp_add_fused, .vector_fmul_window = fdsp_window_rvv,
        .vector_fmul_reverse = fdsp_reverse_rvv, .scalarproduct_float = fdsp_dot_rvv_f32,
        .scalarproduct_double = fdsp_dot_rvv_f64,
    },
    [VFP32] = { .vector_fmul_reverse = fdsp_reverse_vfp },
    [NEON32] = { .vector_fmul = fdsp_armmul, .vector_fmul_scalar = fdsp_armscale,
                 .vector_fmac_scalar = fdsp_fmac_arm, .vector_fmul_add = fdsp_add_arm,
                 .vector_fmul_window = fdsp_window_arm, .vector_fmul_reverse = fdsp_reverse_arm,
                 .scalarproduct_float = fdsp_dot_arm, .butterflies_float = fdsp_butterflies_arm },
    [MIPS_FPU] = { .vector_fmul_window = fdsp_window_mips },
    [ALTIVEC] = { .vector_fmul = fdsp_altivecmul, .vector_fmul_add = fdsp_add_altivec,
                  .vector_fmul_window = fdsp_window_altivec, .vector_fmul_reverse = fdsp_reverse_altivec },
    [VSX] = { .vector_fmul_add = fdsp_add_vsx },
    [VFP_VM] = { .vector_fmul = fdsp_vfp_vmmul, .vector_fmul_window = fdsp_window_vfp_vm,
                 .butterflies_float = fdsp_butterflies_vfp_vm },
};

av_cold AVFloatDSPContext *avpriv_float_dsp_alloc(int bit_exact)
{
    AVFloatDSPContext *s = av_malloc(sizeof(*s));
    uint64_t fmac, dmac, dscale, add, window, reverse, fdot, ddot, fmul, fscale, butterflies, dmul;
    if (!s)
        return NULL;
    av_assert0(vive_fdsp_select(ff_vive_float_dsp_features(av_get_cpu_flags()), bit_exact, &fmac, &dmac, &dscale,
                               &add, &window, &reverse, &fdot, &ddot, &fmul, &fscale, &butterflies, &dmul));
    *s = implementations[NATIVE];
    s->vector_fmul = implementations[fmul].vector_fmul;
    s->vector_dmul = implementations[dmul].vector_dmul;
    s->vector_fmul_scalar = implementations[fscale].vector_fmul_scalar;
    s->butterflies_float = implementations[butterflies].butterflies_float;
    s->vector_fmac_scalar = implementations[fmac].vector_fmac_scalar;
    s->vector_dmac_scalar = implementations[dmac].vector_dmac_scalar;
    s->vector_dmul_scalar = implementations[dscale].vector_dmul_scalar;
    s->vector_fmul_add = implementations[add].vector_fmul_add;
    s->vector_fmul_window = implementations[window].vector_fmul_window;
    s->vector_fmul_reverse = implementations[reverse].vector_fmul_reverse;
    s->scalarproduct_float = implementations[fdot].scalarproduct_float;
    s->scalarproduct_double = implementations[ddot].scalarproduct_double;
    return s;
}
