#define _GNU_SOURCE
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef bool read_fn(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
typedef bool write_fn(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
typedef struct {
    read_fn *read;
    write_fn *write;
    unsigned width, big;
    uint64_t offset;
} field;
#include "fields.h"

int main(void) {
    const uint8_t seed[]={0x81,0xf4,5,0xea,0x34,0x6b,0xc9,0x1e,0,0x82,0xbf,0x7a};
    size_t page=(size_t)sysconf(_SC_PAGESIZE);
    uint8_t *map=mmap(NULL,page*2,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(map!=MAP_FAILED && !mprotect(map,page,PROT_READ|PROT_WRITE));
    size_t reads=0,writes=0;
    for (size_t i=0;i<sizeof fields/sizeof fields[0];i++) {
        const field *f=&fields[i];
        uint64_t max=UINT64_MAX >> ((8-f->width)*8);
        uint64_t values[]={0,max<0x123456?max:0x123456,max,max==UINT64_MAX?max:max+1};
        for (size_t n=0;n<=sizeof seed;n++) {
            uint8_t *p=map+page-n;
            p[-1]=0xda;
            memcpy(p,seed,n);
            uint64_t prior=0xa5+n,hit=19,out=21,word=0;
            bool fits=f->offset<=n && f->width<=n-f->offset;
            if(fits) for(unsigned k=0;k<f->width;k++) {
                unsigned shift=(f->big?f->width-1-k:k)*8;
                word |= (uint64_t)seed[f->offset+k]<<shift;
            }
            assert(f->read(p,n,prior,&hit,&out));
            assert(hit==fits && out==(fits?word:prior));
            assert(!memcmp(seed,p,n) && p[-1]==0xda);
            reads++;
            for(size_t k=0;k<sizeof values/sizeof values[0];k++) {
                uint64_t value=values[k];
                bool ok=fits && value<=max;
                uint8_t expected[sizeof seed];
                memcpy(expected,seed,n); memcpy(p,seed,n);
                if(ok) for(unsigned j=0;j<f->width;j++) {
                    unsigned shift=(f->big?f->width-1-j:j)*8;
                    expected[f->offset+j]=(uint8_t)(value>>shift);
                }
                out=21;
                assert(f->write(p,n,prior,value,&out)==ok);
                assert(out==(ok?prior:21) && !memcmp(expected,p,n) && p[-1]==0xda);
                writes++;
            }
        }
    }
    assert(!munmap(map,page*2));
    printf("%zu guarded reads and %zu guarded writes\n",reads,writes);
}
