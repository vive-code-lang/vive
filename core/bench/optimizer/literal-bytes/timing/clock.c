#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { WAV=1, PNG=2, MD5=3, BANK=256 };
#if TARGET == 2
extern bool vive_entry(const uint8_t *, size_t, uint64_t *, uint64_t *);
#elif TARGET == 1
extern bool vive_entry(const uint8_t *, size_t, uint64_t *);
#else
extern bool vive_entry(uint8_t *, size_t, uint64_t *);
#endif

typedef struct {
    uint8_t bytes[96];
    size_t length;
    uint64_t first, second;
    bool valid;
} sample;
static sample bank[BANK];
static const uint64_t sentinel = UINT64_C(0xfedcba9876543210);
static const uint8_t md5_state[88] = {1,35,69,103,137,171,205,239,254,220,186,152,118,84,50,16};

static uint32_t crc(const uint8_t *p, size_t n) {
    uint32_t x = UINT32_MAX;
    while (n--) {
        x ^= *p++;
        for (int i=0;i<8;i++) x=(x>>1) ^ (0xedb88320u & -(x&1));
    }
    return ~x;
}
static void be32(uint8_t *p, uint32_t x) {
    p[0]=x>>24; p[1]=x>>16; p[2]=x>>8; p[3]=x;
}
static void make(sample *s, unsigned i, int mode) {
    /* Mode 0 has full valid frames, 1 short, 2 bad data, 3 all three in a fixed shuffle. */
    if (mode==3) mode=(i*173u%251u)%3;
    memset(s->bytes,0xa5,sizeof s->bytes);
    uint8_t *p=s->bytes+(i%4);
    s->first=s->second=sentinel;
    if (TARGET==WAV) {
        uint32_t n=(i%7==0)?UINT32_MAX:16+i*23;
        memcpy(p,"RIFF",4); p[4]=n; p[5]=n>>8; p[6]=n>>16; p[7]=n>>24; memcpy(p+8,"WAVE",4);
        s->length=mode==1?i%12:12+i%16;
        if (mode==2) p[(i&1)?8:0]^=0x80;
        s->valid=mode==0;
        if (s->valid) s->first=n==UINT32_MAX?UINT64_MAX:n-4;
    } else if (TARGET==PNG) {
        const uint8_t sig[]={137,80,78,71,13,10,26,10};
        memcpy(p,sig,8); be32(p+8,13); memcpy(p+12,"IHDR",4);
        uint32_t w=1+i%109,h=1+i%81;
        be32(p+16,w); be32(p+20,h); p[24]=8; p[25]=(i&1)?6:2; p[26]=p[27]=0; p[28]=i%2;
        be32(p+29,crc(p+12,17)); s->length=mode==1?i%33:33+i%16;
        if (mode==2) p[(unsigned[]){0,11,12,31}[i%4]]^=0x40;
        s->valid=mode==0;
        if (s->valid) { s->first=w; s->second=h; }
    } else {
        s->length=mode==1?i%88:88+i%3;
        s->valid=mode!=1;
        if (s->valid) s->first=88;
    }
}
static bool invoke(sample *s,unsigned i,uint64_t *a,uint64_t *b) {
    uint8_t *p=s->bytes+(i%4);
#if TARGET == 2
    return vive_entry(p,s->length,a,b);
#else
    (void)b;
    return vive_entry(p,s->length,a);
#endif
}
static uint64_t now(void) {
    struct timespec t; assert(clock_gettime(CLOCK_MONOTONIC,&t)==0);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc,char **argv) {
    assert(argc==3); int mode=atoi(argv[1]); unsigned count=strtoul(argv[2],NULL,10);
    for(unsigned i=0;i<BANK;i++) {
        sample *s=&bank[i]; make(s,i,mode);
        uint8_t expected[sizeof s->bytes]; memcpy(expected,s->bytes,sizeof expected);
        if(TARGET==MD5 && s->valid) memcpy(expected+i%4,md5_state,88);
        uint64_t a=sentinel,b=sentinel;
        assert(invoke(s,i,&a,&b)==s->valid && a==s->first && b==s->second);
        assert(!memcmp(s->bytes,expected,sizeof expected));
    }
    uint64_t cycle=0, tail=0;
    for(unsigned k=0;k<BANK;k++) {
        unsigned i=(k*173u)&(BANK-1);
        const sample *s=&bank[i];
        uint64_t value=s->first+(s->second<<1)+(uint64_t)s->valid;
        if(TARGET==MD5) value+=s->valid?md5_state[i%88]:0xa5;
        cycle+=value;
        if(k<count%BANK) tail+=value;
    }
    const uint64_t expected_digest=(count/BANK)*cycle+tail;
    uint64_t digest=0, start=now();
    for(unsigned k=0;k<count;k++) {
        unsigned i=(k*173u)&(BANK-1); sample *s=&bank[i];
        uint64_t a=sentinel,b=sentinel;
        bool ok=invoke(s,i,&a,&b);
        digest+=a+(b<<1)+(uint64_t)ok;
        if(TARGET==MD5) digest+=s->bytes[i%4+(i%88)];
    }
    uint64_t elapsed=now()-start;
    assert(digest==expected_digest);
    printf("%" PRIu64 " %" PRIu64 "\n",elapsed,digest);
}
