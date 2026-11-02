#define _POSIX_C_SOURCE 200809L
#include <time.h>
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern bool vive_iterate(const uint8_t*,size_t,uint8_t*,size_t,size_t,size_t,uint64_t,uint64_t,uint64_t*);
static uint64_t now(void) {
    struct timespec t;assert(!clock_gettime(CLOCK_MONOTONIC_RAW,&t));
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
static const unsigned char modes[][3]={{0,0,0},{0,1,0},{1,0,0},{1,1,0},{1,2,0},{1,0,1},{1,0,2},{1,1,2}};
int main(int argc,char **argv) {
    assert(argc==4);
    size_t n=strtoull(argv[1],NULL,10),mode=strtoull(argv[2],NULL,10),reps=strtoull(argv[3],NULL,10);
    const unsigned char *a=modes[mode];
    uint8_t *src=malloc(n?n:1),*dst=malloc(n*16+1);assert(src && dst);
    memset(src,'A',n);memset(dst,0xa5,n*16+1);
    const uint8_t mixed[]={'A',0xc2,0xa2,'B',0xf0,0x9f,0x99,0x82,0xe6,0x98,0x9f,0xc3,0xa9,'C','D','E'};
    if(a[0])for(size_t i=0;i+sizeof mixed<=n;i+=sizeof mixed)memcpy(src+i,mixed,sizeof mixed);
    uint64_t count=0,total=0,t0=now();
    for(size_t i=0;i<reps;++i) {
        assert(vive_iterate(src,n,dst,n*16+1,0,n,a[1],a[2],&count));
        total+=count;
    }
    uint64_t elapsed=now()-t0;
    assert(total==count*reps && dst[count*16]==0xa5);
    uint64_t h=17+count;
    for(size_t i=0;i<count*16;++i)h=33*h+dst[i];
    printf("%"PRIu64" %"PRIu64"\n",h*reps,elapsed);
    free(src);free(dst);
}
