/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

bool vive_byte_rows_relation(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
static uint64_t totals[4];
static uint64_t next(uint64_t *state){return *state=*state*UINT64_C(6364136223846793005)+UINT64_C(1442695040888963407);}

/* Use 128-bit arithmetic and compare every row pair independently of the merge. */
static void check(uint64_t a,uint64_t w,uint64_t n,uint64_t p,uint64_t b,uint64_t v,uint64_t m,uint64_t q)
{
    uint64_t got=99,expected=0;
    bool valid=true;
    if(w && n && v && m){
        __uint128_t ae=(__uint128_t)a+(n-1)*(__uint128_t)p+w,be=(__uint128_t)b+(m-1)*(__uint128_t)q+v;
        valid=p<=INT64_MAX && q<=INT64_MAX && (n==1 || p>=w) && (m==1 || q>=v) && ae<=UINT64_MAX && be<=UINT64_MAX;
        if(valid && ae>b && be>a){
            expected=1;
            for(uint64_t i=0;i<n && expected!=2;++i)for(uint64_t j=0;j<m;++j){
                uint64_t x=a+i*p,y=b+j*q;
                if(x<y+v && y<x+w){expected=2;break;}
            }
        }
    }
    assert(vive_byte_rows_relation(a,w,n,p,b,v,m,q,&got)==valid);
    if(valid)assert(got==expected);
    ++totals[valid?expected:3];
}

int main(void)
{
    uint64_t state=64935;
    for(unsigned i=0;i<160000;++i){
        uint64_t a=next(&state)%97,b=next(&state)%113,w=(next(&state)>>17)%19,v=(next(&state)>>19)%17;
        uint64_t n=(next(&state)>>17)%9,m=(next(&state)>>23)%11,p=(next(&state)>>15)%29,q=(next(&state)>>21)%31;
        check(a,w,n,p,b,v,m,q);check(b,v,m,q,a,w,n,p);
        check(UINT64_MAX-a,w,n,p,UINT64_MAX-b,v,m,q);
    }
    const uint64_t large[]={UINT64_MAX,UINT64_C(1)<<63,UINT64_C(1)<<32,INT32_MAX};
    for(unsigned i=0;i<4;++i){check(0,1,large[i],2,0,1,1,0);check(3,2,1,large[i],4,1,1,0);}
    printf("separate=%"PRIu64" interleaved=%"PRIu64" overlapping=%"PRIu64" invalid=%"PRIu64"\n",totals[0],totals[1],totals[2],totals[3]);
}
