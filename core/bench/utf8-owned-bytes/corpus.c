#define _GNU_SOURCE
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "unit.c"

bool text_meter(uint64_t mode,uint64_t value) { (void)mode; (void)value; return true; }

int main(int argc,char **argv) {
    assert(argc==3);
    FILE *input=fopen(argv[1],"rb"),*gold=fopen(argv[2],"rb");
    assert(input && gold);
    size_t page_size=sysconf(_SC_PAGESIZE);
    uint8_t *mapping=mmap(NULL,3*page_size,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(mapping!=MAP_FAILED);
    uint8_t *page=mapping+page_size;
    assert(!mprotect(page,page_size,PROT_READ|PROT_WRITE));
    uint64_t cases=0,valid=0,edges=0;
    int length;
    while((length=fgetc(input))!=EOF) {
        assert(fgetc(input)!=EOF && length<=63);
        size_t n=(size_t)length;
        uint8_t original[64],output[66];
        uint64_t expected,mask,observed=UINT64_MAX;
        assert(fread(original,1,n,input)==n);
        assert(fread(&expected,8,1,gold)==1 && fread(&mask,8,1,gold)==1);
        uint8_t *src=cases%3==0 ? page : cases%3==1 ? page+page_size-n : page+1;
        memcpy(src,original,n);
        memset(output,0xa5,sizeof(output));
        assert(vive_text_transfer(src,n,output+1,n,0,0,&observed));
        assert(observed==expected && !memcmp(output+1,original,n) && !memcmp(src,original,n));
        assert(output[0]==0xa5 && output[n+1]==0xa5);
        valid+=(expected&7)==0;
        edges+=n!=0 && cases%3!=2; ++cases;
    }
    assert(fgetc(gold)==EOF);
    assert(!munmap(mapping,3*page_size));
    fclose(input);fclose(gold);
    printf("%" PRIu64 " transfers, %" PRIu64 " valid, %" PRIu64 " protected input edges\n",cases,valid,edges);
}
