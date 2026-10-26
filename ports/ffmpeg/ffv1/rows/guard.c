/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ffv1_rows_vive.h"

#define RO(x) const uint8_t *x, size_t x##_len
#define RW(x) uint8_t *x, size_t x##_len
bool vive_ffv1_gray_encode(RO(src),RW(dst),RW(row),RW(top),RW(older),RW(q),RW(bank),
                           uint64_t w,uint64_t h,uint64_t key,uint64_t *used);
bool vive_ffv1_gray_decode(RO(src),RW(dst),RW(row),RW(top),RW(older),RW(q),RW(bank),
                           uint64_t w,uint64_t h,uint64_t has_previous,uint64_t *key);

int main(void)
{
    unsigned frames=0,cuts=0,short_work=0,footers=0;
    for (unsigned w=1;w<=66;w+=13) {
        unsigned h=3+w%6, pixels=w*h, rw=(w+2)*2, ow=w*2, cap=pixels*4+64;
        uint8_t *src=malloc(pixels), *out=malloc(cap), *image=malloc(pixels);
        uint8_t *row=malloc(rw), *top=malloc(rw), *older=malloc(ow), *quant=malloc(2560), *bank=malloc(5328);
        assert(src && out && image && row && top && older && quant && bank);
        for (int pattern=0;pattern<3;++pattern) {
            for (unsigned i=0;i<pixels;++i)
                src[i]=pattern==0 ? 0 : pattern==1 ? 37*(i*i+i/w) : (i/5%3 ? 255 : 0);
            uint64_t used=0xdeed,key=0xbeef;
            assert(vive_ffv1_gray_encode(src,pixels,out,cap,row,rw,top,rw,older,ow,quant,2560,bank,5328,w,h,1,&used));
            uint8_t *exact=malloc(used);
            assert(exact);
            memcpy(exact,out,used);
            assert(vive_ffv1_gray_decode(exact,used,image,pixels,row,rw,top,rw,older,ow,quant,2560,bank,5328,w,h,0,&key));
            assert(key==1 && !memcmp(src,image,pixels));++frames;
            for (size_t n=0;n<used;++n) {
                uint8_t *shorter=malloc(n?n:1);
                assert(shorter);
                memcpy(shorter,exact,n);
                key=0xbeef;
                assert(!vive_ffv1_gray_decode(shorter,n,image,pixels,row,rw,top,rw,older,ow,quant,2560,bank,5328,w,h,0,&key));
                assert(key==0xbeef);
                free(shorter);++cuts;
            }
            key=0xbeef;
            assert(!vive_ffv1_gray_decode(exact,used,image,pixels,row,rw-1,top,rw,older,ow,quant,2560,bank,5328,w,h,0,&key));
            assert(!vive_ffv1_gray_decode(exact,used,image,pixels,row,rw,top,rw,older,ow,quant,2559,bank,5328,w,h,0,&key));
            assert(!vive_ffv1_gray_decode(exact,used,image,pixels,row,rw,top,rw,older,ow,quant,2560,bank,5327,w,h,0,&key));
            assert(key==0xbeef);short_work+=3;
            free(exact);
        }
        free(bank);free(quant);free(older);free(top);free(row);free(image);free(out);free(src);
    }
    for (size_t n=1;n<33;++n) {
        for (unsigned ec=0;ec<=2;++ec) {
            size_t f=3+5*!!ec;
            uint8_t *p=malloc(n+f);assert(p);memset(p,0x9c,n+f);
            uint64_t total=0xbeef, at, span, payload;
            assert(!vive_ffv1_slice_seal(p,n+f-1,n,0,3,ec,0,&total) && total==0xbeef);
            assert(vive_ffv1_slice_seal(p,n+f,n,0,3,ec,0,&total) && total==n+f);
            assert(vive_ffv1_slice_tail(p,n+f,n+f,0,3,ec,&at,&span,&payload));
            assert(at==0 && span==n+f && payload==n);
            ++footers;free(p);
        }
    }
    printf("{\"frames\":%u,\"short_physical_packets\":%u,\"short_work_views\":%u,\"exact_footers\":%u}\n",
           frames,cuts,short_work,footers);
}
