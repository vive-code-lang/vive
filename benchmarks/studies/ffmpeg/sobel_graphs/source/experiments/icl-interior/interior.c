/* Private codegen control over the real d560d501 checked ICL callback. */
/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stddef.h>
#include <stdint.h>
#ifdef SOBEL_WIDE_CONTROL
#include <immintrin.h>
#endif

/* The driver copies the intact private functions before the original public
   export into this header. The original object supplies the slow reference. */
#include "original_icl_helpers.h"
extern bool vive_sobel_icl_fma_reference(const uint8_t *, size_t, const uint8_t *, size_t,
    const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static int covers(size_t length, size_t width, uint64_t offset) {
    return width <= length && offset <= length - width;
}

static void scalar_block(const uint8_t *top, const uint8_t *mid, const uint8_t *bot,
                         uint8_t *dst, size_t width, uint64_t l, uint64_t m, uint64_t r,
                         uint32_t scale, uint32_t bias) {
    uint64_t fused = 1, unsigned_lane = 1, peak = 255;
    for (size_t j = 0; j < width; j++) {
        uint64_t a = top[l+j], b = top[m+j], c = top[r+j], d = mid[l+j], f = mid[r+j];
        uint64_t g = bot[l+j], h = bot[m+j], i = bot[r+j], value;
        vv_p_2(&a,&b,&c,&d,&f,&g,&h,&i,&scale,&bias,&fused,&unsigned_lane,&peak,&value);
        dst[j] = (uint8_t)value;
    }
}

#ifdef SOBEL_WIDE_CONTROL
static inline __m512i read16(const uint8_t *src) {
    return _mm512_cvtepu8_epi32(_mm_loadu_si128((const __m128i *)src));
}

/* Match sobel_clip on its unsigned 8-bit branch using only integer operations
   so the narrowing itself cannot set additional sticky FP flags. */
static inline __m512i clip16(__m512 adjusted) {
    __m512i bits = _mm512_castps_si512(adjusted);
    __m512i low = _mm512_set1_epi32(0x3f800000);
    __m512i high = _mm512_set1_epi32(0x437f0000);
    __mmask16 middle = _mm512_cmp_epu32_mask(bits,low,_MM_CMPINT_GE)
                     & _mm512_cmp_epu32_mask(bits,high,_MM_CMPINT_LT);
    __mmask16 saturated = (_mm512_cmp_epu32_mask(bits,high,_MM_CMPINT_GE)
                         & _mm512_cmp_epu32_mask(bits,_mm512_set1_epi32(0x80000000u),_MM_CMPINT_LT))
                         | _mm512_cmp_epu32_mask(bits,_mm512_set1_epi32(0xbf800000u),_MM_CMPINT_GE);
    __m512i significand = _mm512_or_si512(_mm512_and_si512(bits,_mm512_set1_epi32(0x7fffff)),_mm512_set1_epi32(0x800000));
    __m512i shift = _mm512_sub_epi32(_mm512_set1_epi32(150),_mm512_srli_epi32(bits,23));
    __m512i out = _mm512_maskz_srlv_epi32(middle,significand,shift);
    return _mm512_mask_set1_epi32(out,saturated,255);
}

static void wide_block(const uint8_t *top, const uint8_t *mid, const uint8_t *bot,
                       uint8_t *dst, size_t width, uint64_t l, uint64_t m, uint64_t r,
                       uint32_t scale, uint32_t bias) {
    __m512 slope = _mm512_set1_ps(vv_ieee_f32(scale)), delta = _mm512_set1_ps(vv_ieee_f32(bias));
    for (size_t j = 0; j < width; j += 16) {
        __m512i a=read16(top+l+j), b=read16(top+m+j), c=read16(top+r+j);
        __m512i d=read16(mid+l+j), f=read16(mid+r+j);
        __m512i g=read16(bot+l+j), h=read16(bot+m+j), i=read16(bot+r+j);
        __m512i base = _mm512_sub_epi32(i,a);
        __m512i gx = _mm512_add_epi32(base,_mm512_add_epi32(_mm512_slli_epi32(_mm512_sub_epi32(h,b),1),_mm512_sub_epi32(g,c)));
        __m512i gy = _mm512_add_epi32(base,_mm512_add_epi32(_mm512_slli_epi32(_mm512_sub_epi32(f,d),1),_mm512_sub_epi32(c,g)));
        __m512 x=_mm512_cvtepi32_ps(_mm512_abs_epi32(gx)), y=_mm512_cvtepi32_ps(_mm512_abs_epi32(gy));
        __m512 sum = _mm512_fmadd_ps(y,y,_mm512_mul_ps(x,x));
        __m512 adjusted = _mm512_fmadd_ps(_mm512_sqrt_ps(sum),slope,delta);
        _mm512_mask_cvtepi32_storeu_epi8(dst+j,(__mmask16)-1,clip16(adjusted));
    }
}
#endif

bool vive_sobel_icl_fma(const uint8_t *top, size_t n0, const uint8_t *mid, size_t n1,
                        const uint8_t *bot, size_t n2, uint8_t *dst, size_t width,
                        uint64_t l, uint64_t m, uint64_t r, uint64_t scale, uint64_t bias) {
    if (width < 16 || scale > UINT32_MAX || bias > UINT32_MAX ||
        !covers(n0,width,l) || !covers(n0,width,m) || !covers(n0,width,r) ||
        !covers(n1,width,l) || !covers(n1,width,r) ||
        !covers(n2,width,l) || !covers(n2,width,m) || !covers(n2,width,r) ||
        !vv_ieee_admitted() || !vv_byte_range_valid(top,n0) || !vv_byte_range_valid(mid,n1) ||
        !vv_byte_range_valid(bot,n2) || !vv_byte_range_valid(dst,width) ||
        vv_byte_ranges_overlap(top,n0,dst,width) || vv_byte_ranges_overlap(mid,n1,dst,width) ||
        vv_byte_ranges_overlap(bot,n2,dst,width))
        return vive_sobel_icl_fma_reference(top,n0,mid,n1,bot,n2,dst,width,l,m,r,scale,bias);
    size_t bulk = width & ~(size_t)15;
#ifdef SOBEL_WIDE_CONTROL
    wide_block(top,mid,bot,dst,bulk,l,m,r,scale,bias);
#else
    scalar_block(top,mid,bot,dst,bulk,l,m,r,scale,bias);
#endif
    if (bulk == width) return true;
    return vive_sobel_icl_fma_reference(top,n0,mid,n1,bot,n2,dst+bulk,width-bulk,l+bulk,m+bulk,r+bulk,scale,bias);
}
