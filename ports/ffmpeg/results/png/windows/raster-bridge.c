#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define PNG_SAMPLER(NAME) \
    bool vive_png_##NAME##_real(const uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *); \
    bool vive_png_##NAME(const uint8_t *src,size_t sn,uint8_t *residual,size_t unused,uint8_t *row,size_t rn,uint8_t *out,size_t on,uint64_t w,uint64_t h,uint64_t ch,uint64_t adam,uint64_t key,uint64_t *written) { \
        (void)residual; (void)unused; \
        return vive_png_##NAME##_real(src,sn,row,rn,out,on,w,h,ch,adam,key,written); \
    }
PNG_SAMPLER(offset)
PNG_SAMPLER(window)
