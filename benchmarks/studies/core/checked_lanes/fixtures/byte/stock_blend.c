/* Compile the unchanged FFmpeg 8.1.1 generic and assembly callbacks. */
#include "libavutil/eval.h"
#define DEPTH 8
#include "libavfilter/blend_modes.c"

void stock_c_xor(const uint8_t *top, const uint8_t *bottom, uint8_t *out, size_t n) {
    FilterParams param = {.mode = BLEND_XOR, .opacity = 1};
    blend_xor_8bit(top,n,bottom,n,out,n,n,1,&param,NULL);
}
extern void ff_blend_xor_avx2(const uint8_t *,ptrdiff_t,const uint8_t *,ptrdiff_t,
                              uint8_t *,ptrdiff_t,ptrdiff_t,ptrdiff_t,FilterParams *,SliceParams *);
extern void ff_blend_xor_sse2(const uint8_t *,ptrdiff_t,const uint8_t *,ptrdiff_t,
                              uint8_t *,ptrdiff_t,ptrdiff_t,ptrdiff_t,FilterParams *,SliceParams *);
void stock_avx_xor(const uint8_t *a,const uint8_t *b,uint8_t *d,size_t n) {
    FilterParams p={.mode=BLEND_XOR,.opacity=1};
    ff_blend_xor_avx2(a,n,b,n,d,n,n,1,&p,NULL);
}
void stock_sse_xor(const uint8_t *a,const uint8_t *b,uint8_t *d,size_t n) {
    FilterParams p={.mode=BLEND_XOR,.opacity=1};
    ff_blend_xor_sse2(a,n,b,n,d,n,n,1,&p,NULL);
}
