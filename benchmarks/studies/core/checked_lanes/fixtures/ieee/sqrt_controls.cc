#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <immintrin.h>
#if defined(__clang__)
#pragma STDC FENV_ACCESS ON
#pragma STDC FP_CONTRACT OFF
#elif defined(__GNUC__)
#pragma GCC optimize ("no-fast-math","rounding-math","fp-contract=off")
#endif
static inline void one(const uint8_t *src,uint8_t *dst) {
    float x;std::memcpy(&x,src,4);float y=std::sqrt(x);std::memcpy(dst,&y,4);
}
extern "C" void cpp_sqrt(const uint8_t *src,uint8_t *dst,size_t bytes) {
    for(size_t i=0;i<bytes;i+=4)one(src+i,dst+i);
}
extern "C" void packed_sqrt(const uint8_t *src,uint8_t *dst,size_t bytes) {
    size_t i=0;
    for(;bytes-i>=16;i+=16){__m128 x;std::memcpy(&x,src+i,16);__m128 y=_mm_sqrt_ps(x);std::memcpy(dst+i,&y,16);}
    for(;i<bytes;i+=4)one(src+i,dst+i);
}
extern "C" void avx_sqrt(const uint8_t *src,uint8_t *dst,size_t bytes) {
    size_t i=0;
    for(;bytes-i>=32;i+=32){__m256 x;std::memcpy(&x,src+i,32);__m256 y=_mm256_sqrt_ps(x);std::memcpy(dst+i,&y,32);}
    for(;i<bytes;i+=4)one(src+i,dst+i);
}
