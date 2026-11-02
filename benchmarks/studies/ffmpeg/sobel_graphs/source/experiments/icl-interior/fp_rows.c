/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#include <assert.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include <xmmintrin.h>

typedef bool Row(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                 uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern Row vive_sobel_icl_fma, vive_sobel_icl_fma_reference;

struct FP {
    uint32_t mxcsr;
    uint16_t x87_control, x87_flags;
};

static struct FP state(void) {
    struct FP s;
    s.mxcsr = _mm_getcsr();
    __asm__ volatile("fnstcw %0" : "=m"(s.x87_control));
    __asm__ volatile("fnstsw %0" : "=am"(s.x87_flags));
    s.x87_flags &= 0x3f;
    return s;
}

static int same_fp(struct FP a, struct FP b) {
    return a.mxcsr==b.mxcsr && a.x87_control==b.x87_control && a.x87_flags==b.x87_flags;
}

static void seed_flags(int round, int seed) {
    assert(fesetround(round)==0);
    assert(feclearexcept(FE_ALL_EXCEPT)==0);
    if (seed) assert(feraiseexcept(FE_DIVBYZERO)==0);
}

int main(void) {
    static const unsigned sizes[] = {0,1,2,5,15,16,17,18,31,32,33,47,48,49,63,64,65,95};
    static const int rounds[] = {FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    static const uint64_t bits[][2] = {
        {0x3f600000,0xbf000000}, {0x42008000,0xc231b9f8}, {0,0xbfa00000},
        {0xc0f00000,0x43d50000}, {0x7f800000,0}, {0xff800000,0xff800000},
        {0x7fc001ab,0xffc00456}, {0xff800007,0x7fc00002},
        {0x7f7fffff,0x7f7fffff}, {1,0x80000001}, {0x100000000ULL,0}, {0xb4a00000,0x3f7fffff}
    };
    const size_t page=(size_t)sysconf(_SC_PAGESIZE);
    uint8_t *mem[2][4];
    for(int a=0;a<2;a++) for(int i=0;i<4;i++) {
        mem[a][i]=mmap(NULL,2*page,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
        assert(mem[a][i]!=MAP_FAILED && mprotect(mem[a][i]+page,page,PROT_NONE)==0);
    }
    uint64_t calls=0, readonly=0, aliases=0, successes=0, prefix=0, status_cases=0;
    for(size_t iw=0;iw<sizeof(sizes)/sizeof(*sizes);iw++) for(int layout=0;layout<5;layout++)
    for(int shape=0;shape<4;shape++) for(size_t ib=0;ib<sizeof(bits)/sizeof(*bits);ib++)
    for(int mode=0;mode<4;mode++) for(int seed=0;seed<2;seed++) {
        size_t width=sizes[iw], n[4]={width+6,width+6,width+6,width};
        uint64_t off[3]={2,0,5};
        if(shape==1 && width) n[2]=width+2;
        if(shape==2) off[1]=UINT64_MAX;
        if(shape==3) off[0]=off[1]=off[2]=3;
        uint8_t *p[2][4];
        for(int a=0;a<2;a++) for(int k=0;k<4;k++) {
            p[a][k]=mem[a][k]+page-n[k];
            for(size_t j=0;j<n[k];j++)p[a][k][j]=k==3?0xe5:(uint8_t)(j*97+k*53+width*17);
        }
        for(int a=0;a<2;a++) {
            if(layout==1) {p[a][1]=p[a][0];n[1]=n[0];}
            if(layout==2) {p[a][1]=p[a][0]+1;n[1]=n[0]-1;}
            if(layout==3) {p[a][1]=p[a][2]=p[a][0];n[1]=n[2]=n[0];}
            if(layout==4) p[a][3]=p[a][0]+1;
        }
        bool ok[2]; struct FP fp[2]; uint8_t before[128]; memcpy(before,p[0][3],width);
        for(int a=0;a<2;a++) {
            seed_flags(rounds[mode],seed);
            Row *fn=a?vive_sobel_icl_fma:vive_sobel_icl_fma_reference;
            ok[a]=fn(p[a][0],n[0],p[a][1],n[1],p[a][2],n[2],p[a][3],width,
                     off[0],off[1],off[2],bits[ib][0],bits[ib][1]);
            fp[a]=state();
        }
        int different=ok[0]!=ok[1] || !same_fp(fp[0],fp[1]);
        for(int k=0;k<4;k++) different|=memcmp(p[0][k],p[1][k],n[k])!=0;
        if(different) {
            fprintf(stderr,"first mismatch width=%zu layout=%d shape=%d scale/bias=%"PRIx64"/%"PRIx64" mode=%d seed=%d ok=%d/%d mxcsr=%x/%x x87=%x/%x\n",
                    width,layout,shape,bits[ib][0],bits[ib][1],mode,seed,ok[0],ok[1],fp[0].mxcsr,fp[1].mxcsr,fp[0].x87_flags,fp[1].x87_flags);
            for(size_t j=0;j<width;j++)if(p[0][3][j]!=p[1][3][j]) {fprintf(stderr,"first destination byte %zu: %u/%u\n",j,p[0][3][j],p[1][3][j]);break;}
            return 1;
        }
        calls++; successes+=ok[0];readonly+=layout>=1&&layout<=3;aliases+=layout==4&&width;
        prefix+=!ok[0]&&memcmp(before,p[0][3],width)!=0;status_cases+=mode==0&&!!(fp[0].mxcsr&0x3f);
    }
    assert(fesetround(FE_TONEAREST)==0 && calls && successes && prefix && aliases && readonly && status_cases);
    for(int a=0;a<2;a++) for(int i=0;i<4;i++)assert(munmap(mem[a][i],2*page)==0);
    printf("{\"calls\":%"PRIu64",\"success\":%"PRIu64",\"readonly_alias\":%"PRIu64",\"write_alias\":%"PRIu64",\"prefix\":%"PRIu64",\"nonzero_nearest_mxcsr\":%"PRIu64"}\n",
        calls,successes,readonly,aliases,prefix,status_cases);
}
