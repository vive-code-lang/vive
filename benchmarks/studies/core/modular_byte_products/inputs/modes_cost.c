#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <valgrind/callgrind.h>
extern bool vive_transform(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t);

int main(int argc,char **argv) {
    assert(argc==3);
    uint64_t kind=strtoull(argv[1],NULL,10);
    size_t n=strtoull(argv[2],NULL,10);
    uint8_t *src=malloc(n),*dst=malloc(n);
    assert(src && dst);
    for(size_t i=0;i<n;++i)src[i]=(uint8_t)(i*19+(i>>3));
    CALLGRIND_START_INSTRUMENTATION;
    for(unsigned j=0;j<16;++j)assert(vive_transform(src,n,dst,n,n,kind,29+j));
    CALLGRIND_STOP_INSTRUMENTATION;
    for(size_t i=0;i<n;++i) {
        uint64_t x=src[i], key=44;
        assert(dst[i]==(uint8_t)(kind==0?(x^key):kind==1?x+key:(x*kind)^key));
    }
    printf("%zu calls-bytes matched for mode %llu\n",16*n,(unsigned long long)kind);
    free(dst);free(src);
}
