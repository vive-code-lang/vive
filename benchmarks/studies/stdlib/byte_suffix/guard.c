#define _GNU_SOURCE
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

bool vive_byte_trim_end(const uint8_t *, size_t, uint64_t, uint64_t *);

int main(void)
{
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *base = mmap(NULL, 3*page, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(base != MAP_FAILED && mprotect(base+page,page,PROT_READ|PROT_WRITE)==0);
    const uint64_t values[] = {0,1,127,128,254,255,256,UINT64_MAX};
    size_t cases = 0;
    for (size_t n=0; n<=65; ++n) {
        for (size_t suffix=0; suffix<=n; ++suffix) {
            for (size_t v=0; v<sizeof(values)/sizeof(*values); ++v) {
                const uint64_t value=values[v];
                for (int edge=0; edge<2; ++edge) {
                    uint8_t *p=edge ? base+2*page-n : base+page;
                    for (size_t i=0; i<n-suffix; ++i) p[i]=(uint8_t)(19*i+67);
                    memset(p+n-suffix,(uint8_t)value,suffix);
                    size_t expected=n;
                    while(expected && p[expected-1]==value) --expected;
                    uint64_t result=UINT64_MAX;
                    assert(vive_byte_trim_end(p,n,value,&result) && result==expected);
                    ++cases;
                }
            }
        }
    }
    assert(munmap(base,3*page)==0);
    printf("%zu borrowed byte suffixes matched a backward scan at both protected boundaries\n",cases);
}
