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
extern bool vive_observe_bounded(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_copy_or_propagate(uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_raw_copy(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *);

static uint64_t bounded(uint8_t *p, size_t size, uint64_t a, uint64_t b,
                        uint64_t read_stop, uint64_t write_stop, bool interior) {
    uint64_t value=233, reason;
    for (;;) {
        if (!interior) {
            if (a>=read_stop) { reason=0; break; }
            if (a>=size) { reason=2; break; }
            value=p[a];
        }
        if (b>=size) { reason=3; break; }
        p[b++]=(uint8_t)value;
        ++a;
        if (b>=write_stop) { reason=1; break; }
        interior=false;
    }
    return (((a*17+b)*31+reason)*257+value)*2;
}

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
    const uint64_t spans[][4]={
        {0,10,4,16},{0,10,8,14},{0,10,4,14},{10,0,16,5},
        {2,3,11,13},{3,2,12,11},{3,3,9,9},{4,2,4,9},{0,7,4,6},
        {0,3,13,16},{1,4,19,22},{5,2,18,15},
        {13,1,19,20},{0,13,15,19},{UINT64_MAX,0,8,4},{0,UINT64_MAX,8,4}
    };
    for (size_t n=0;n<sizeof spans/sizeof *spans;++n) for (unsigned interior=0;interior<2;++interior) {
        size_t len=16, start=page-len;
        const uint64_t *s=spans[n];
        memcpy(got,seed,page); memcpy(want,seed,page);
        uint64_t expected=bounded(want+start,len,s[0],s[1],s[2],s[3],interior), out;
        assert(vive_observe_bounded(got+start,len,s[0],s[1],s[2],s[3],interior,&out));
        assert(out==expected && !memcmp(got,want,page));
    }
    const size_t widths[]={0,1,7,8,9,16,31,32};
    for (size_t n=0;n<sizeof widths/sizeof *widths;++n) {
        size_t width=widths[n], start=page-63;
        uint64_t out=91;
        memcpy(got,seed,page); memcpy(want,seed,page);
        bool fits=2*width<=63;
        if (fits) memcpy(want+start+width,want+start,width);
        assert(vive_copy_or_propagate(got+start,63,width,0,&out)==fits);
        assert(out==(fits?width:91) && !memcmp(got,want,page));
        memcpy(got,seed,page); memcpy(want,seed,page);
        uint64_t expected=bounded(want+start,63,0,1,width,width,false);
        assert(vive_copy_or_propagate(got+start,63,width,1,&out));
        assert(out==expected && !memcmp(got,want,page));
        memcpy(got,seed,page); memcpy(want,seed,page);
        for (size_t i=0;i<width;++i) want[start+1+i]=want[start+i];
        assert(vive_raw_copy(got+start,62,got+start+1,62,width,&out));
        assert(out==width && !memcmp(got,want,page));
    }
    printf("%zu sequential scans, %zu one-byte propagations, %zu refusals after writes and %zu bounded scans matched memory and scalar results\n",
           cases,propagated,partial,2*sizeof spans/sizeof *spans);
    free(want); free(seed);
    assert(munmap(map,3*page)==0);
}
