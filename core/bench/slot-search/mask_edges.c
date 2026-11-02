#define _GNU_SOURCE
#include "vive_core.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

extern bool vive_mask(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*,uint64_t*);

static uint64_t scalar(const unsigned char *flags,size_t cap,uint64_t start) {
    uint64_t result=0;
    if (start<cap) for (size_t i=0;i<64 && i<cap-start;++i)
        result|=(uint64_t)(flags[start+i]!=0)<<i;
    return result;
}

int main(void) {
    size_t page=(size_t)sysconf(_SC_PAGESIZE);
    unsigned char *block=mmap(NULL,page*3,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(block!=MAP_FAILED && !mprotect(block+page,page,PROT_READ|PROT_WRITE));
    size_t caps[]={0,1,7,8,9,15,31,32,63,64,65,95,127,128,129,255,511,page};
    unsigned direct=0, emitted=0;
    for (unsigned side=0;side<2;++side) for (unsigned c=0;c<sizeof(caps)/sizeof(*caps);++c) {
        size_t cap=caps[c];
        unsigned char *bytes=side ? block+page : block+2*page-cap;
        uint64_t starts[]={0,1,7,8,31,32,63,64,cap/2,cap?cap-1:0,cap,cap+1,UINT64_MAX};
        for (uint64_t pattern=0;pattern<260;++pattern) {
            uint64_t flags=pattern<256 ? pattern*UINT64_C(0x0101010101010101) :
                (pattern==256 ? UINT64_C(1)<<63 : pattern==257 ? 1 : pattern==258 ? UINT64_C(0xfedcba9876543210) : UINT64_MAX);
            size_t live=0;
            for (size_t i=0;i<cap;++i) {bytes[i]=(flags>>(i%64))&1;live+=bytes[i];}
            vv_slots slots={NULL,bytes,live,cap};
            for (size_t j=0;j<sizeof(starts)/sizeof(*starts);++j) {
                uint64_t start=starts[j],wanted=scalar(bytes,cap,start);
                assert(vv_slots_mask(&slots,start)==wanted);++direct;
                if (side || cap>129 || (pattern<256 && pattern%17)) continue;
                for (unsigned via=0;via<3;++via) {
                    uint64_t got=0,count=0;
                    assert(vive_mask(cap,start,flags,via,&got,&count) && got==wanted && count==live);++emitted;
                }
            }
        }
    }
    assert(!munmap(block,page*3));
    printf("%u guarded word masks and %u exported owned/shared/aliased masks matched\n",direct,emitted);
}
