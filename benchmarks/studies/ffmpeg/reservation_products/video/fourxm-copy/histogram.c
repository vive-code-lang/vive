/* Tally the real registered predictor arguments without modifying the exported body. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
static uint64_t calls[4][8][2][2][3];

extern bool __real_vive_fourxm_predict(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,
                                      uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
bool __wrap_vive_fourxm_predict(const uint8_t *src,size_t n,uint8_t *dst,size_t m,uint64_t s,uint64_t d,
                                uint64_t motion,uint64_t w,uint64_t h,uint64_t stride,uint64_t scale,uint64_t dc,uint64_t big)
{
    if (w>3 || !h || h>8 || scale>1) abort();
    unsigned sign=motion==0 ? 1 : (int64_t)motion<0 ? 0 : 2;
    calls[w][h-1][scale][dc!=0][sign]++;
    return __real_vive_fourxm_predict(src,n,dst,m,s,d,motion,w,h,stride,scale,dc,big);
}
__attribute__((destructor)) static void report_fourxm_calls(void)
{
    const char *file=getenv("FOURXM_COUNT_FILE");
    if (!file) return;
    FILE *out=fopen(file,"w");
    if (!out) abort();
    fputs("log2width,height,scale,dc_nonzero,motion_sign,calls\n",out);
    for (unsigned w=0;w<4;w++) for (unsigned h=0;h<8;h++)
        for (unsigned scale=0;scale<2;scale++) for (unsigned dc=0;dc<2;dc++)
            for (unsigned sign=0;sign<3;sign++) if(calls[w][h][scale][dc][sign])
                fprintf(out,"%u,%u,%u,%u,%d,%"PRIu64"\n",w,h+1,scale,dc,(int)sign-1,calls[w][h][scale][dc][sign]);
    fclose(out);
}
