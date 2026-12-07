#define _GNU_SOURCE
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern bool vive_byte_copy_range(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
extern bool vive_move_checked(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_fill_checked(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_byte_is_periodic(const uint8_t *, size_t, uint64_t, uint64_t *);
extern bool vive_byte_is_filled(const uint8_t *, size_t, uint64_t, uint64_t *);

static uint8_t *page, *seed, *wanted;
static size_t capacity;
static unsigned moves, fills;

static bool fits(uint64_t start, uint64_t n, uint64_t size) {
    return start <= size && n <= size-start;
}

static void move_case(size_t base, size_t len, uint64_t src, uint64_t dst, uint64_t n) {
    memcpy(page, seed, capacity);
    memcpy(wanted, seed, capacity);
    bool valid = fits(src,n,len) && fits(dst,n,len);
    if (valid) memcpy(wanted+base+dst, seed+base+src, n);
    assert(vive_byte_copy_range(len ? seed+base : NULL,len,len ? page+base : NULL,len,src,dst,n) == valid);
    assert(!memcmp(wanted,page,capacity));
    memcpy(page, seed, capacity);
    uint64_t out = UINT64_MAX;
    assert(vive_move_checked(len ? page+base : NULL,len,src,dst,n,&out) == valid);
    assert(out == (valid ? n : UINT64_MAX) && !memcmp(wanted,page,capacity));
    ++moves;
}

static void fill_case(size_t base, size_t len, uint64_t start, uint64_t n, uint64_t value) {
    memcpy(page, seed, capacity);
    memcpy(wanted, seed, capacity);
    bool valid = fits(start,n,len) && value <= UINT8_MAX;
    if (valid) memset(wanted+base+start, value, n);
    uint64_t out = UINT64_MAX;
    assert(vive_fill_checked(len ? page+base : NULL,len,start,n,value,&out) == valid);
    assert(out == (valid ? n : UINT64_MAX) && !memcmp(wanted,page,capacity));
    ++fills;
}

int main(void) {
    capacity = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *map = mmap(NULL, capacity*3, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    assert(map != MAP_FAILED);
    page = map+capacity;
    assert(mprotect(page,capacity,PROT_READ|PROT_WRITE)==0);
    seed=malloc(capacity); wanted=malloc(capacity);
    assert(seed && wanted);
    for (size_t i=0;i<capacity;++i) seed[i]=(uint8_t)(17*i + (i>>3) + 91);
    const uint64_t values[]={0,1,0x80,255,256,UINT64_MAX};
    for (size_t len=0;len<=18;++len) for (size_t side=0;side<2;++side) {
        size_t base=side ? capacity-len : 0;
        for (size_t a=0;a<=len+1;++a) for (size_t n=0;n<=len+1;++n) {
            for (size_t b=0;b<=len+1;++b) move_case(base,len,a,b,n);
            for (size_t j=0;j<sizeof values/sizeof *values;++j) fill_case(base,len,a,n,values[j]);
        }
    }
    const size_t lengths[]={33,65,257,1024,capacity};
    for (size_t t=0;t<sizeof lengths/sizeof *lengths;++t) for (size_t side=0;side<2;++side) {
        size_t len=lengths[t], base=side ? capacity-len : 0;
        const uint64_t offsets[]={0,1,7,8,len/2,len-1,len,len+1,UINT64_MAX};
        for (size_t x=0;x<sizeof offsets/sizeof *offsets;++x) {
            uint64_t a=offsets[x];
            for (size_t y=0;y<sizeof offsets/sizeof *offsets;++y) {
                uint64_t b=offsets[y], last=a>b?a:b;
                const uint64_t counts[]={0,1,7,8,9,17,len/2,len,len+1,UINT64_MAX,last<=len?len-last:0};
                for (size_t j=0;j<sizeof counts/sizeof *counts;++j) move_case(base,len,a,b,counts[j]);
            }
            for (size_t j=0;j<sizeof values/sizeof *values;++j) {
                fill_case(base,len,a,a<=len?len-a:0,values[j]);
                fill_case(base,len,a,UINT64_MAX,values[j]);
            }
        }
    }
    // The last copy of a 3-byte pattern has only two bytes before the guard page.
    uint8_t *tail = page + capacity - 8;
    memcpy(tail, "abcabcab", 8);
    uint64_t matches = 0;
    assert(vive_byte_is_periodic(tail, 8, 3, &matches) && matches);
    tail[7] ^= 1;
    assert(vive_byte_is_periodic(tail, 8, 3, &matches) && !matches);
    assert(vive_byte_is_periodic(tail, 8, UINT64_MAX, &matches) && matches);
    assert(!vive_byte_is_periodic(NULL, 0, 0, &matches) && matches);
    assert(vive_byte_is_filled(NULL, 0, 0, &matches) && matches);
    assert(!vive_byte_is_filled(NULL, 0, 256, &matches) && matches);
    memset(tail, 255, 8);
    assert(vive_byte_is_filled(tail, 8, 255, &matches) && matches);
    assert(vive_byte_is_filled(tail, 8, 0, &matches) && !matches);
    tail[7] = 0;
    assert(vive_byte_is_filled(tail, 8, 255, &matches) && !matches);
    // An output slot inside the writable view must refuse without changing it.
    memcpy(page,seed,capacity);
    assert(!vive_move_checked(page,capacity,0,1,17,(uint64_t *)(void *)page));
    assert(!vive_fill_checked(page,capacity,1,17,0,(uint64_t *)(void *)page));
    assert(!memcmp(seed,page,capacity));
    printf("%u copies, %u moves, %u fills, 2 raw result aliases matched the complete protected page\n",moves,moves,fills);
    free(seed); free(wanted);
    assert(munmap(map,capacity*3)==0);
}
