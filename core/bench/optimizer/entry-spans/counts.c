#include "vive_core.h"
#include <assert.h>
#include <stdio.h>

int main(void) {
    const size_t limit=SIZE_MAX/sizeof(uint64_t);
    const uint64_t ends[]={0,1,4,63,limit-1,limit,limit+1,UINT64_MAX};
    const uintptr_t addresses[]={0,1,_Alignof(uint64_t),UINTPTR_MAX-7};
    const size_t counts[]={0,1,2,3,4,5,63,64,65,limit-1,limit,limit+1,SIZE_MAX};
    size_t calls=0;
    for (size_t k=0;k<sizeof ends/sizeof *ends;++k) {
        for (size_t i=0;i<sizeof addresses/sizeof *addresses;++i) {
            for (size_t j=0;j<sizeof counts/sizeof *counts;++j) {
                const size_t n=counts[j];
                size_t bytes=0;
                const bool want=n>ends[k] && n<=limit && addresses[i]%_Alignof(uint64_t)==0;
                bool ok=vv_rt_word_span_required((const uint64_t *)addresses[i],n,ends[k],&bytes);
                assert(ok==want && (!ok || bytes==n*sizeof(uint64_t)));
                ++calls;
            }
        }
    }
    printf("%zu word-count and alignment combinations agree.\n",calls);
}
