/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "qtrle_vive.h"

static const uint8_t body[] = {
    0,0,0,0, 0,0,
    1, 0xf0, 1,2,3, 255,                  /* whole first row */
    2, 2, 4,5,6, 7,8,9, 0,3, 0xfe, 1,2,3, 255,
    1, 255,
    2, 0xfe, 7,8,9, 255, 0
};

int main(void)
{
    enum { width=16, height=4, pitch=53, span=(height-1)*pitch+width*3 };
    uint32_t state=2400;
    for (int k=0;k<4096;++k) {
        size_t n = k < (int)sizeof(body)+1 ? k : sizeof(body);
        uint8_t *src = malloc(n ? n : 1), *dst = malloc(span);
        if (!src || !dst)
            abort();
        memcpy(src,body,n);
        if (n>=4)
            src[3]=(uint8_t)n;
        if (k>(int)sizeof(body)) {
            state=1664525U*state+1013904223U;
            size_t at=6+(state%(n-6));
            src[at]^=(uint8_t)(1U<<(k&7));
        }
        memset(dst,0xa5,span);
        uint64_t out=UINT64_MAX;
        int valid = vive_qtrle_rgb24(src,n,dst,span,width,height,pitch,k&1,&out);
        if (!valid && out!=UINT64_MAX)
            return 1;
        for(size_t i=0;i<span;++i) {
            if ((!valid || i%pitch>=width*3) && dst[i]!=0xa5)
                return 2;
        }
        free(dst);
        free(src);
    }
    return 0;
}
