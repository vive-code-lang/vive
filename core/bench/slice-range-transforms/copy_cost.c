#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static uint64_t begin, elapsed;
static uint64_t now(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC_RAW,&t)==0);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
bool copy_clock_start(uint64_t pos) { (void)pos;begin=now();return true; }
bool copy_clock_stop(uint64_t pos) { (void)pos;elapsed+=now()-begin;return true; }

#ifdef VIVE_COPY
typedef bool Copy(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,
                  uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern Copy vive_copy_word, vive_copy_f32, vive_copy_f64;
#else
void stock_copy_worker(uint64_t,const uint64_t *,uint64_t *,size_t,size_t,size_t,size_t);
#endif
int main(int argc,char **argv) {
    assert(argc==6);
    uint64_t kind=strtoull(argv[1],0,10), n=strtoull(argv[2],0,10), first=strtoull(argv[3],0,10);
    uint64_t count=strtoull(argv[4],0,10), repeats=strtoull(argv[5],0,10), m=count+2;
    uint64_t *raw=malloc((n+m)*8), *out=malloc((n+m)*8), total=0;
    assert(raw && out && first<=n && count<=n-first);
    for (size_t i=0;i<n+m;++i) {
        uint64_t value=(UINT64_C(0x9e3779b97f4a7c15)*(i+17)) ^ UINT64_C(0x7ff80000651209af);
        raw[i]=kind==1 ? (uint32_t)value : value;
    }
#ifdef VIVE_COPY
    Copy *fns[]={vive_copy_word,vive_copy_f32,vive_copy_f64};
#endif
    for(uint64_t j=0;j<repeats;++j) {
#ifdef VIVE_COPY
        uint64_t result=0;
        assert(fns[kind]((uint8_t*)raw,(n+m)*8,(uint8_t*)out,(n+m)*8,n,n,m,1,count,
                         first,first+count,&result) && result==(n<<2|1));
#else
        stock_copy_worker(kind,raw,out,n,m,first,count);
#endif
        uint64_t image=17;
        for(size_t i=0;i<n+m;++i)image=image*131+out[i];
        total+=image;
    }
    free(out);free(raw);
    printf("%"PRIu64" %"PRIu64"\n",total,elapsed);
}
