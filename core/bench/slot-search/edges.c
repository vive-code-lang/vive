#define _GNU_SOURCE
#include "vive_core.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

extern bool vive_search(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *, uint64_t *);

static uint64_t first(const unsigned char *flags, uint64_t cap, uint64_t start, uint64_t limit) {
    for (uint64_t i = start; i < cap && i < limit; ++i)
        if (flags[i]) return i;
    return limit;
}

int main(void) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    unsigned char *base = mmap(NULL, page*3, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    assert(base != MAP_FAILED && mprotect(base+page,page,PROT_READ|PROT_WRITE) == 0);
    const uint64_t sizes[] = {0,1,2,7,8,9,15,16,17,31,32,33,63,64,65,127,256,page-3,page};
    unsigned direct = 0, exported = 0;
    for (size_t ci=0; ci<sizeof(sizes)/sizeof(*sizes); ++ci) {
        uint64_t cap=sizes[ci];
        const uint64_t bounds[]={0,1,7,8,9,16,63,cap/2,cap ? cap-1 : 0,cap,cap+1,UINT64_MAX};
        for (unsigned side=0; side<2; ++side) {
            unsigned char *flags = base+page+(side ? page-cap : 0);
            vv_slots slots = {.used=flags, .cap=cap};
            for (unsigned mode=0; mode<4; ++mode) {
                uint64_t target=cap ? cap-1 : 0, count=0;
                for (size_t i=0; i<cap; ++i) {
                    flags[i] = mode==1 || (mode==2 && i==target) || (mode==3 && i%8==target%8);
                    count+=flags[i];
                }
                for (size_t a=0; a<sizeof(bounds)/sizeof(*bounds); ++a)
                    for (size_t b=0; b<sizeof(bounds)/sizeof(*bounds); ++b) {
                        uint64_t lo=bounds[a], hi=bounds[b], want=first(flags,cap,lo,hi);
                        assert(vv_slots_find(&slots,lo,hi)==want);
                        ++direct;
                        if (side || cap>127) continue;
                        for (unsigned via=0; via<3; ++via) {
                            uint64_t got=0, payload=0, live=0;
                            assert(vive_search(cap,mode,target,lo,hi,via,&got,&payload,&live));
                            assert(got==want && live==count && payload==(want==hi ? UINT64_MAX : want^90));
                            ++exported;
                        }
                    }
            }
        }
    }
    assert(munmap(base,page*3)==0);
    printf("%u protected searches, %u exported owned/shared/aliased-index cases matched\n", direct,exported);
}
