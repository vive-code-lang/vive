#include <immintrin.h>
#include <cstddef>
#include <cstdint>
#include <cstring>

static float word(const uint8_t* base, size_t i) {
    float v;
    std::memcpy(&v, base + 4*i, 4);
    return v;
}
static __m256d column(__m256d sum, float q, __m128 m) {
    auto d = _mm256_sub_pd(_mm256_set1_pd(q), _mm256_cvtps_pd(m));
    return _mm256_add_pd(sum, _mm256_mul_pd(d,d));
}
extern "C" size_t manual_rows(const uint8_t* q, const uint8_t* m, uint8_t* out, size_t width, size_t rows) {
    size_t r=0;
    for (; rows-r>=4; r+=4) {
        auto sum=_mm256_setzero_pd();
        size_t c=0;
        for (; width-c>=4; c+=4) {
            __m128 a[4];
            for(size_t l=0;l<4;++l) std::memcpy(a+l, m+4*((r+l)*width+c),16);
            _MM_TRANSPOSE4_PS(a[0],a[1],a[2],a[3]);
            for(size_t l=0;l<4;++l) sum=column(sum,word(q,c+l),a[l]);
        }
        for(; c<width; ++c) {
            auto x=_mm_setr_ps(word(m,r*width+c),word(m,(r+1)*width+c),word(m,(r+2)*width+c),word(m,(r+3)*width+c));
            sum=column(sum,word(q,c),x);
        }
        auto result=_mm256_cvtpd_ps(sum);
        auto mag=_mm_and_si128(_mm_castps_si128(result),_mm_set1_epi32(0x7fffffff));
        if (_mm_movemask_epi8(_mm_cmpgt_epi32(mag,_mm_set1_epi32(0x7f800000)))) break;
        std::memcpy(out+4*r,&result,16);
    }
    return r;
}
