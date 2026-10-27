#define _GNU_SOURCE
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef bool (*Scan)(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_observe_up(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_observe_down(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);

static uint64_t reference(uint8_t *p,size_t size,uint64_t a,uint64_t b,uint64_t n,bool down) {
    uint64_t value=233;
    while (n) {
        if (down) { --a; --b; }
        if (a>=size) break;
        value=p[a];
        if (b>=size) break;
        p[b]=(uint8_t)value;
        if (!down) { ++a; ++b; }
        --n;
    }
    return (((a*17+b)*31+n)*257+value)*2+(n==0);
}

int main(void) {
    size_t page=(size_t)sysconf(_SC_PAGESIZE);
    uint8_t *map=mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(map!=MAP_FAILED && mprotect(map+page,page,PROT_READ|PROT_WRITE)==0);
    uint8_t *got=map+page,*want=malloc(page),*seed=malloc(page);
    assert(want && seed);
    for (size_t i=0;i<page;++i) seed[i]=(uint8_t)(i*17+(i>>3)+43);
    size_t cases=0,propagated=0,partial=0;
    const size_t lengths[]={0,1,4,8,16,19,64,257,page};
    for (size_t l=0;l<sizeof lengths/sizeof *lengths;++l) {
        size_t len=lengths[l];
        const uint64_t positions[]={0,1,2,7,len/2,len?len-1:0,len,len+1,UINT64_MAX};
        const uint64_t counts[]={0,1,2,7,8,16,len/2,len,len+1,UINT64_MAX};
        for (unsigned side=0;side<2;++side) for (unsigned down=0;down<2;++down)
        for (size_t si=0;si<sizeof positions/sizeof *positions;++si)
        for (size_t di=0;di<sizeof positions/sizeof *positions;++di)
        for (size_t ci=0;ci<sizeof counts/sizeof *counts;++ci) {
            size_t base=side?page-len:0;
            uint64_t a=positions[si],b=positions[di],n=counts[ci],out=91;
            memcpy(got,seed,page); memcpy(want,seed,page);
            uint64_t h=reference(want+base,len,a,b,n,down);
            Scan call=down?vive_observe_down:vive_observe_up;
            assert(call(len?got+base:NULL,len,a,b,n,&out) && out==h && !memcmp(got,want,page));
            if (!(h&1) && memcmp(seed,want,page)) ++partial;
            // A one-byte-gap move in the hazardous direction propagates the
            // seed byte; a snapshot move would instead retain the second byte.
            if (n>=2 && (h&1) && ((!down && a+1==b) || (down && b+1==a))) {
                size_t at=down ? b-2 : b+1;
                size_t original=down ? a-2 : a+1;
                if (want[base+at]!=seed[base+original]) ++propagated;
            }
            ++cases;
        }
    }
    assert(propagated && partial);
    printf("%zu sequential scans, %zu one-byte propagations and %zu refusals after writes matched full memory and registers\n",
           cases,propagated,partial);
    free(want); free(seed);
    assert(munmap(map,3*page)==0);
}
