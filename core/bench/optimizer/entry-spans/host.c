#define _GNU_SOURCE
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

bool vive_frame(uint64_t, uint8_t *, size_t, const uint64_t *, size_t, uint64_t *, uint64_t *);
bool vive_written_first(uint8_t *, size_t, const uint64_t *, size_t, uint64_t *);
bool vive_huge(const uint64_t *, size_t, uint64_t *);
bool vive_recover(const uint64_t *, size_t, uint64_t *);

int main(void) {
    size_t page=(size_t)sysconf(_SC_PAGESIZE);
    uint8_t *mapping=mmap(NULL,2*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(mapping!=MAP_FAILED && !mprotect(mapping,page,PROT_READ|PROT_WRITE));
    uint64_t *end=(uint64_t *)(mapping+page);
    for (int i=1;i<=20;++i) end[-i]=(uint64_t)i;
    assert(!mprotect(mapping,page,PROT_READ));
    size_t calls=0;
    for (size_t n=0;n<=12;++n) {
        const uint64_t *words=end-n;
        for (size_t k=0;k<=1;++k) {
            for (unsigned mode=0;mode<=2;++mode) {
                uint8_t byte=53;
                uint64_t sum=71, echo=73;
                bool written=k && n>4;
                bool ok=vive_frame(mode,&byte,k,words,n,&sum,&echo);
                assert(ok==(written && !mode));
                assert(byte==(written ? words[4] : 53));
                assert(sum==(ok ? words[2]+words[1] : 71) && echo==(ok ? words[4] : 73));
                ++calls;
            }
            uint8_t byte=53;
            uint64_t sum=71;
            bool ok=vive_written_first(&byte,k,words,n,&sum);
            assert(ok==(k && n>4) && byte==(k ? 19 : 53));
            assert(sum==(ok ? words[4]+words[2]+words[1] : 71));
            ++calls;
        }
        uint64_t out=71;
        assert(!vive_huge(words,n,&out) && out==71); ++calls;
        assert(vive_recover(words,n,&out) && out==(n==0 ? 37 : n<3 ? words[0] : words[0]+words[2]+words[1])); ++calls;
    }
    uint8_t byte=53;
    uint64_t outputs[]={71,73};
    assert(!vive_frame(0,&byte,1,end-5,5,outputs,outputs) && byte==53 && outputs[0]==71); ++calls;
    assert(!vive_frame(0,(uint8_t *)outputs,1,end-5,5,outputs,outputs+1) && outputs[0]==71); ++calls;
    assert(!vive_frame(0,&byte,1,end-5,SIZE_MAX,outputs,outputs+1) && byte==53); ++calls;
    assert(!vive_frame(0,&byte,1,(const uint64_t *)(uintptr_t)3,5,outputs,outputs+1) && byte==53); ++calls;
    assert(!vive_frame(0,&byte,1,(const uint64_t *)(UINTPTR_MAX-7),5,outputs,outputs+1) && byte==53); ++calls;
    assert(!vive_frame(0,NULL,1,end-2,2,outputs,outputs+1) && outputs[0]==71 && outputs[1]==73); ++calls;
    assert(vive_recover((const uint64_t *)(uintptr_t)3,0,outputs) && outputs[0]==37); ++calls;
    assert(vive_recover(NULL,0,outputs) && outputs[0]==37); ++calls;
    assert(!vive_huge(end-5,SIZE_MAX,outputs) && outputs[0]==37); ++calls;
    assert(!munmap(mapping,2*page));
    printf("%zu native calls agree on protected boundaries, aliases and preceding byte writes.\n",calls);
}
