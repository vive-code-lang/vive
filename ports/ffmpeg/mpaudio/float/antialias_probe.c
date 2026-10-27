/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <fenv.h>

typedef bool Stage(uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t*);
Stage vive_mp3_antialias_float, split_antialias, fault_antialias;
bool vive_mp3_aa_pair(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*,uint64_t*);
void ref_arm(uint32_t*,unsigned,unsigned);
void ref_split(uint32_t*,unsigned,unsigned);

static unsigned calls,deny;
bool fault_pair(uint64_t x,uint64_t y,uint64_t cs,uint64_t ca,uint64_t *l,uint64_t *r) {
    if(++calls==deny) return false;
    return vive_mp3_aa_pair(x,y,cs,ca,l,r);
}

static uint32_t random32(unsigned i,unsigned seed) {
    uint32_t x=i+seed*257+13;
    x=(x^(x>>16))*UINT32_C(0x85ebca6b);
    x=(x^(x>>13))*UINT32_C(0xc2b2ae35);
    return x^(x>>16);
}

static uint32_t input(unsigned i,unsigned seed,unsigned profile) {
    static const uint32_t rails[]={0,0x80000000,1,0x80000001,0x007fffff,0x00800000,0x7f7fffff,
                                   0xff7fffff,0x7f800000,0xff800000,0x7fc0abcd,0xffc00087,
                                   0x7f800013,0xff800099,0x3f421738,0x3fc6747a};
    uint32_t x=random32(i,seed);
    if(profile==0) return (x&0x807fffffu) | ((95+x%54)<<23);
    if(profile==1) return rails[(i+seed)%16];
    if(profile==2) return x&0x807fffffu;
    return x;
}

static void pack(uint8_t *dst,const uint32_t *src,unsigned big) {
    for(unsigned i=0;i<576;++i) for(unsigned j=0;j<4;++j)
        dst[4*i+j]=(uint8_t)(src[i]>>(8*(big ? 3-j : j)));
}

static uint32_t unpack(const uint8_t *src,unsigned big) {
    uint32_t w=0;
    for(unsigned j=0;j<4;++j) w|=(uint32_t)src[j]<<(8*(big ? 3-j : j));
    return w;
}

static bool quiet_nan(uint32_t x) { return (x&0x7fc00000)==0x7fc00000; }
static unsigned granules,finite_differences,nan_payload_differences;

static void compare(unsigned block,unsigned mixed,unsigned profile,unsigned seed) {
    uint32_t src[576],arm[576],split[576];
    unsigned boundaries=block==2?mixed:31;
    for(unsigned i=0;i<576;++i) src[i]=input(i,seed,profile);
    memcpy(arm,src,sizeof src); memcpy(split,src,sizeof src);
    ref_arm(arm,block,mixed); ref_split(split,block,mixed);
    for(unsigned i=0;i<576;++i)
        finite_differences+=arm[i]!=split[i] && !quiet_nan(arm[i]) && !quiet_nan(split[i]);
    for(unsigned big=0;big<2;++big) {
        uint8_t h[2306],scratch[1986];
        for(unsigned control=0;control<2;++control) {
            uint64_t count=UINT64_MAX;
            memset(h,0xa5,sizeof h); memset(scratch,0x71,sizeof scratch); pack(h+1,src,big);
            Stage *stage=control ? split_antialias : vive_mp3_antialias_float;
            const uint32_t *expected=control ? split : arm;
            assert(stage(h+1,2304,scratch+1,boundaries*64,block,mixed,big,&count));
            assert(count==boundaries && h[0]==0xa5 && h[2305]==0xa5 &&
                   scratch[0]==0x71 && scratch[boundaries*64+1]==0x71);
            for(unsigned i=0;i<576;++i) {
                uint32_t got=unpack(h+1+4*i,big);
                if(got!=expected[i]) {
                    if(quiet_nan(got) && quiet_nan(expected[i])) ++nan_payload_differences;
                    else { fprintf(stderr,"%s word %u block %u mixed %u profile %u seed %u expected %08x got %08x\n",
                                   control?"split":"arm",i,block,mixed,profile,seed,expected[i],got); assert(false); }
                }
            }
        }
        ++granules;
    }
}

static void witnesses(void) {
    /* Row 0 separates both outputs by one ulp. Row 7 is an original
     * compl.bit pair from frame offset 0, granule 0, channel 0. */
    const struct { unsigned row; uint32_t x,y,lo,split_lo; } rows[]={
        {0,0x3f421738,0x3fc6747a,0x3fb951e9,0x3fb951e8},
        {7,0xc3c58000,0x42095e6e,0xc3c56f64,0xc3c56f63}};
    for(unsigned n=0;n<2;++n) {
        uint32_t a[576]={0},b[576];
        unsigned l=17-rows[n].row,r=18+rows[n].row;
        a[l]=rows[n].x; a[r]=rows[n].y; memcpy(b,a,sizeof b);
        ref_arm(a,2,1); ref_split(b,2,1);
        assert(a[l]==rows[n].lo && b[l]==rows[n].split_lo);
        if(!n) assert(a[r]==0x3f707d19 && b[r]==0x3f707d18);
    }
}

static unsigned refusals(void) {
    union { uint64_t aligned; uint8_t data[2304]; } h;
    uint8_t src[2304],tmp[1984],scratch[1984];
    memset(h.data,0xa5,sizeof h.data); memcpy(src,h.data,sizeof src);
    memset(tmp,0x71,sizeof tmp); memcpy(scratch,tmp,sizeof tmp);
    uint64_t count=0xac2087;
    unsigned n=0;
#define REFUSE(stage,hs,p,ts,b,m,e) do { \
    assert(!stage(h.data,hs,p,ts,b,m,e,&count) && count==0xac2087 && !memcmp(h.data,src,sizeof src)); ++n; \
} while(0)
    REFUSE(vive_mp3_antialias_float,2303,tmp,1984,0,0,0);
    REFUSE(vive_mp3_antialias_float,2304,tmp,1983,0,0,0);
    REFUSE(vive_mp3_antialias_float,2304,tmp,63,2,1,0);
    REFUSE(vive_mp3_antialias_float,2304,tmp,1984,4,0,0);
    REFUSE(vive_mp3_antialias_float,2304,tmp,1984,2,2,0);
    REFUSE(vive_mp3_antialias_float,2304,tmp,1984,0,0,2);
    REFUSE(vive_mp3_antialias_float,2304,h.data+4,1984,0,0,0);
    assert(!memcmp(tmp,scratch,sizeof tmp));
    assert(fesetround(FE_UPWARD)==0);
    REFUSE(vive_mp3_antialias_float,2304,tmp,1984,0,0,0);
    assert(fesetround(FE_TONEAREST)==0 && !memcmp(tmp,scratch,sizeof tmp));
#if defined(__aarch64__)
    uint64_t fpcr; __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    uint64_t flush=fpcr|(UINT64_C(1)<<24);
    __asm__ volatile("msr fpcr, %0" :: "r"(flush));
    REFUSE(vive_mp3_antialias_float,2304,tmp,1984,2,1,0);
    __asm__ volatile("msr fpcr, %0" :: "r"(fpcr));
    assert(!memcmp(tmp,scratch,sizeof tmp));
#endif
    for(unsigned k=0;k<3;++k) {
        deny=(unsigned[]){1,29,248}[k]; calls=0;
        REFUSE(fault_antialias,2304,tmp,1984,0,0,0);
        assert(calls==deny);
    }
    return n;
}

int main(void) {
    witnesses();
    for(unsigned b=0;b<4;++b) for(unsigned m=0;m<2;++m) for(unsigned p=0;p<4;++p)
        for(unsigned seed=0;seed<8;++seed) compare(b,m,p,seed);
    assert(finite_differences>0);
    printf("{\"paired_granules\":%u,\"finite_stock_vs_split_word_differences\":%u,"
           "\"arithmetic_nan_payload_differences\":%u,\"atomic_refusals\":%u}\n",
           granules,finite_differences,nan_payload_differences,refusals());
    return 0;
}
