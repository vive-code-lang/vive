#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "record_images.h"

extern int sort_offsets(const void *,const void *);
extern bool vive_record_sort(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern void rust_record_sort(uint8_t *,size_t);

bool vive_record_compare(const uint8_t *a,size_t an,const uint8_t *b,size_t bn,uint64_t *out) {
    assert(an==8 && bn==8);
    int c=sort_offsets(a,b);
    *out=c<0 ? 0 : c>0 ? 2 : 1;
    return true;
}

static uint64_t ns(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC_RAW,&t)==0);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}

static uint64_t digest(const uint8_t *data,size_t len) {
    uint64_t value=17;
    for(size_t i=0;i<len;++i) value=value*131+data[i];
    return value;
}

__attribute__((noinline)) void record_work(uint8_t *data,size_t n) {
#if defined(VIVE_SORT)
    uint64_t comparisons;
    assert(vive_record_sort(data,n*8,0,n,8,&comparisons));
#elif defined(RUST_SORT)
    rust_record_sort(data,n);
#else
    qsort(data,n,8,sort_offsets);
#endif
}

int main(int argc,char **argv) {
    assert(argc==3);
    unsigned which=(unsigned)strtoul(argv[1],NULL,10);
    uint64_t repeats=strtoull(argv[2],NULL,10);
    size_t n=record_counts[which], size=n*8;
    _Alignas(uint32_t) uint8_t data[256*8];
    uint64_t sum=0,elapsed=0;
    for(uint64_t i=0;i<repeats;++i) {
        memcpy(data,record_images[which],size);
        uint64_t start=ns();
        record_work(data,n);
        elapsed+=ns()-start;
        sum+=digest(data,size);
    }
    printf("%"PRIu64" %"PRIu64"\n",sum,elapsed);
}
