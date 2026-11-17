/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if VIVE_STEREO_FLOAT
#define checked_stereo vive_mp3_stereo_float
#else
#define checked_stereo vive_mp3_stereo_fixed
#endif

bool checked_stereo(uint8_t*,size_t,uint8_t*,size_t,const uint8_t*,size_t,uint64_t,uint64_t,
                           uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
void ref_init(void);
unsigned ref_stereo(int32_t*,int32_t*,const uint8_t*,unsigned,unsigned,unsigned,unsigned,unsigned,unsigned);

static uint32_t word(unsigned i,unsigned salt) {
    uint32_t x=i+71*salt+5;
    x=(x^(x>>16))*UINT32_C(0x85ebca6b);
    x=(x^(x>>13))*UINT32_C(0xc2b2ae35);
    x ^= x >> 16;
#if VIVE_STEREO_FLOAT
    return (x & 0x807fffffu) | ((40 + (x >> 24) % 152) << 23);
#else
    return x;
#endif
}

static void pack(uint8_t *dst,const int32_t *src,unsigned big) {
    for(unsigned i=0;i<576;++i) for(unsigned j=0;j<4;++j)
        dst[4*i+j]=(uint32_t)src[i]>>(8*(big ? 3-j : j));
}

static unsigned pairs, barriers, all_intensity, some_intensity;

static void compare(unsigned rate,unsigned block,unsigned mixed,unsigned lsf,unsigned parity,unsigned mode,
                    unsigned profile,int barrier) {
#if VIVE_STEREO_FLOAT
    const uint32_t rails[]={0,1,0x33800000,0x80000000,0xbf800000,0x80000001,0x7fffff,0x40000000};
#else
    const uint32_t rails[]={0,1,UINT32_MAX,INT32_MIN,INT32_MAX,0x80000001,0x7ffffffe,0x40000000};
#endif
    int32_t left[576],right[576],expect_l[576],expect_r[576];
    uint8_t sf[40],saved_sf[40];
    unsigned seed=rate*7+block+lsf+mixed+parity;
    unsigned compress=(lsf?510:14)+parity;
    for(unsigned i=0;i<576;++i) {
        left[i]=profile%2 ? rails[(i+seed)%8] : word(i,seed);
        right[i]=profile==0 ? word(i,seed+9) : profile==4 && i<180 && i%19==1 ? rails[(i+1)%8] : 0;
    }
#if VIVE_STEREO_FLOAT
    for (unsigned i=0; i<576; ++i)
        if (right[i] == 0 && i % 2) right[i] = INT32_MIN;
    if (barrier >= 0) right[barrier] = 0x80000001;
#else
    if (barrier >= 0) right[barrier] = INT32_MIN;
#endif
    for(unsigned i=0;i<40;++i) {
        unsigned pos=(i+seed)%(lsf?16:7);
        sf[i]=profile==2 && i%5==2 ? 255 : profile==3 && i%4==1 ? (lsf?16:7) : pos;
    }
    memcpy(saved_sf,sf,sizeof sf); memcpy(expect_l,left,sizeof left); memcpy(expect_r,right,sizeof right);
    unsigned intensity=ref_stereo(expect_l,expect_r,sf,rate,block,mixed,lsf,compress,mode);
    for(unsigned big=0;big<2;++big) {
        uint8_t l[2306],r[2306],want[2304];
        memset(l,0xa5,sizeof l); memset(r,0x5a,sizeof r);
        pack(l+1,left,big); pack(r+1,right,big);
        uint64_t hits=UINT64_MAX;
        assert(checked_stereo(l+1,2304,r+1,2304,sf,40,rate,block,mixed,lsf,compress,mode,big,&hits));
        assert(hits==intensity);
        pack(want,expect_l,big); assert(!memcmp(l+1,want,sizeof want));
        pack(want,expect_r,big); assert(!memcmp(r+1,want,sizeof want));
        assert(!memcmp(sf,saved_sf,sizeof sf) && l[0]==0xa5 && l[2305]==0xa5 && r[0]==0x5a && r[2305]==0x5a);
        if(barrier<0) ++pairs; else ++barriers;
        all_intensity+=(hits==576); some_intensity+=(hits>0 && hits<576);
    }
}

static unsigned refusals(void) {
    struct Planes { uint8_t l[2304],r[2304],sf[40]; } p,initial;
    memset(&p,0xa5,sizeof p); initial=p;
    uint64_t result=0x123456;
    unsigned cases=0;
#define REFUSE(l,ln,r,rn,s,sn,rate,block,mixed,lsf,comp,mode,big) do { \
    assert(!checked_stereo(l,ln,r,rn,s,sn,rate,block,mixed,lsf,comp,mode,big,&result)); \
    assert(result==0x123456 && !memcmp(&p,&initial,sizeof p)); ++cases; \
} while(0)
    REFUSE(p.l,2303,p.r,2304,p.sf,40,8,2,1,1,511,3,0);
    REFUSE(p.l,2304,p.r,2303,p.sf,40,8,2,1,1,511,3,0);
    REFUSE(p.l,2304,p.r,2304,p.sf,39,8,2,1,1,511,3,0);
    REFUSE(p.l,2304,p.r,2304,p.sf,40,9,2,1,1,511,3,0);
    REFUSE(p.l,2304,p.r,2304,p.sf,40,8,4,1,1,511,3,0);
    REFUSE(p.l,2304,p.r,2304,p.sf,40,8,2,2,1,511,3,0);
    REFUSE(p.l,2304,p.r,2304,p.sf,40,8,2,1,2,511,3,0);
    REFUSE(p.l,2304,p.r,2304,p.sf,40,8,2,1,0,16,3,0);
    REFUSE(p.l,2304,p.r,2304,p.sf,40,8,2,1,1,512,3,0);
    REFUSE(p.l,2304,p.r,2304,p.sf,40,8,2,1,1,511,4,0);
    REFUSE(p.l,2304,p.r,2304,p.sf,40,8,2,1,1,511,3,2);
    REFUSE(p.l,2304,p.l,2304,p.sf,40,8,2,1,1,511,3,0);
    REFUSE(p.l,2304,p.r,2304,p.r+4,40,8,2,1,1,511,3,0);
#if VIVE_STEREO_FLOAT
    assert(!fesetround(FE_UPWARD));
    REFUSE(p.l,2304,p.r,2304,p.sf,40,8,2,1,1,511,3,0);
    assert(!fesetround(FE_TONEAREST));
#endif
    return cases;
}

int main(void) {
    ref_init();
    for(unsigned rate=0;rate<9;++rate) for(unsigned block=0;block<4;++block)
        for(unsigned mixed=0;mixed<2;++mixed) for(unsigned lsf=0;lsf<2;++lsf)
            for(unsigned parity=0;parity<2;++parity) for(unsigned mode=0;mode<4;++mode)
                for(unsigned profile=0;profile<5;++profile)
                    compare(rate,block,mixed,lsf,parity,mode,profile,-1);
    const unsigned rates[]={0,3,8};
    for(unsigned r=0;r<3;++r) for(unsigned shape=0;shape<3;++shape)
        for(int line=0;line<576;++line) for(unsigned mode=1;mode<=3;mode+=2)
            compare(rates[r],shape?2:0,shape==2,r!=0,line&1,mode,1,line);
    printf("{\"shape_and_gain_pairs\":%u,\"single_right_line_pairs\":%u,\"full_intensity_pairs\":%u,"
           "\"partial_intensity_pairs\":%u,\"atomic_refusals\":%u}\n",pairs,barriers,all_intensity,some_intensity,refusals());
    return 0;
}
