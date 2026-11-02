#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>

extern bool vive_checked(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t);

int main(int argc,char **argv) {
    assert(argc==3);
    size_t n=strtoull(argv[1],NULL,10), stop=strtoull(argv[2],NULL,10);
    assert(stop<=n);
    uint8_t *a=malloc(n),*b=malloc(n),*out=malloc(n);
    assert(a && b && out);
    for(size_t i=0;i<n;++i) { a[i]=1+i%13; b[i]=1+i%11; }
    if(stop<n) { a[stop]=128; b[stop]=2; }
    memset(out,199,n);
    const unsigned reps=stop==0?4096:16;
    CALLGRIND_START_INSTRUMENTATION;
    for(unsigned r=0;r<reps;++r)assert(vive_checked(a,n,b,n,out,n,n)==(stop==n));
    CALLGRIND_STOP_INSTRUMENTATION;
    for(size_t i=0;i<n;++i)assert(out[i]==(i<stop?a[i]*b[i]:199));
    printf("%u calls, %zu checked prefix bytes per call\n",reps,stop);
    free(a);free(b);free(out);
}
