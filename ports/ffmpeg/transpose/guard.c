/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "transpose_api.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BUFFER 35000
static uint8_t src[BUFFER], dst[BUFFER], expected[BUFFER], original[BUFFER];
static const uint64_t poison = UINT64_C(0xace02469de13b507);
static unsigned cases, negatives;

static void positive(int w, int h, int first, int end, int unit, int sn, int dn, int dir)
{
    const int ss=w*unit+5, ds=h*unit+7, rows=end-first;
    size_t source_span=(h-1)*ss+w*unit, target_span=rows ? (rows-1)*ds+h*unit : 0;
    uint8_t *s=src+3, *d=dst+5, *e=expected+5;
    memset(src,0xcd,sizeof src); memset(dst,0xab,sizeof dst); memcpy(expected,dst,sizeof dst);
    for(int y=0;y<h;y++) for(int x=0;x<w;x++) for(int b=0;b<unit;b++)
        s[(sn ? h-1-y:y)*ss+x*unit+b]=(uint8_t)(91*y+37*x+13*b+17);
    memcpy(original,src,sizeof src);
    for(int y=first;y<end;y++) for(int x=0;x<h;x++) {
        int sx=(dir&2) ? w-1-y:y, sy=(dir&1) ? h-1-x:x;
        memcpy(e+(dn ? end-1-y:y-first)*ds+x*unit,s+(sn ? h-1-sy:sy)*ss+sx*unit,unit);
    }
    uint64_t result=poison;
    bool ok=vive_transpose_slice(s,source_span,d,target_span,w,h,first,end,unit,ss,ds,sn,dn,dir,&result);
    if (!ok || result!=(uint64_t)rows*h*unit || memcmp(dst,expected,sizeof dst) || memcmp(src,original,sizeof src)) {
        fprintf(stderr,"wrong pixels or guards: %dx%d [%d,%d) unit %d signs %d/%d dir %d\n",w,h,first,end,unit,sn,dn,dir);
        exit(1);
    }
    cases++;
}

static void negative(const uint8_t *s,size_t sn,uint8_t *d,size_t dn,uint64_t w,uint64_t h,
                     uint64_t first,uint64_t end,uint64_t unit,uint64_t ss,uint64_t ds,
                     uint64_t sr,uint64_t dr,uint64_t dir)
{
    uint64_t out=poison;
    memset(src,0x12,sizeof src); memset(dst,0x34,sizeof dst);
    memcpy(original,src,sizeof src); memcpy(expected,dst,sizeof dst);
    bool ok=vive_transpose_slice(s,sn,d,dn,w,h,first,end,unit,ss,ds,sr,dr,dir,&out);
    if(ok || out!=poison || memcmp(src,original,sizeof src) || memcmp(dst,expected,sizeof dst)) {
        fprintf(stderr,"invalid case %u published bytes or scalar\n",negatives); exit(1);
    }
    negatives++;
}

int main(void)
{
    const int sizes[]={1,2,7,8,9,16,19};
    const int steps[]={1,2,3,4,6,8,12,16};
    for(size_t a=0;a<sizeof sizes/sizeof *sizes;a++) for(size_t b=0;b<sizeof sizes/sizeof *sizes;b++)
        for(size_t u=0;u<sizeof steps/sizeof *steps;u++) for(int signs=0;signs<4;signs++) for(int dir=0;dir<4;dir++) {
            int w=sizes[a],h=sizes[b];
            positive(w,h,0,w,steps[u],signs&1,signs>>1,dir);
            positive(w,h,w/3,w-w/3,steps[u],signs&1,signs>>1,dir);
            positive(w,h,w,w,steps[u],signs&1,signs>>1,dir);
        }
    /* 5×3 RGB24, pitches 17/11. Exact complete spans are 49/53 bytes. */
    negative(src,48,dst,53,5,3,0,5,3,17,11,0,0,0);
    negative(src,49,dst,52,5,3,0,5,3,17,11,0,0,0);
    negative(src,49,dst,53,5,3,0,5,3,14,11,0,0,0);
    negative(src,49,dst,53,5,3,0,5,3,17,8,0,0,0);
    negative(src,49,dst,53,5,3,0,6,3,17,11,0,0,0);
    negative(src,49,dst,53,5,3,3,2,3,17,11,0,0,0);
    negative(src,49,dst,53,0,3,0,0,3,17,11,0,0,0);
    negative(src,49,dst,53,5,0,0,5,3,17,11,0,0,0);
    negative(src,49,dst,53,UINT64_MAX,3,0,5,3,17,11,0,0,0);
    negative(src,49,dst,53,5,3,0,5,5,17,11,0,0,0);
    negative(src,49,dst,53,5,3,0,5,3,UINT64_MAX,11,0,0,0);
    negative(src,49,dst,53,5,3,0,5,3,17,11,3,0,0);
    negative(src,49,dst,53,5,3,0,5,3,17,11,0,2,0);
    negative(src,49,dst,53,5,3,0,5,3,17,11,0,0,4);
    negative(src,49,src+2,53,5,3,0,5,3,17,11,0,0,0);
    puts("{"); printf("  \"exact_cases\": %u,\n  \"atomic_refusals\": %u\n}\n",cases,negatives);
    return 0;
}
