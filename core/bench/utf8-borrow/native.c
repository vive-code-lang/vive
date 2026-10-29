#define _GNU_SOURCE
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

bool audit_scan(const uint8_t *,size_t,uint64_t *);
bool audit_views(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);

int main(int argc, char **argv) {
    assert(argc==5);
    size_t page_size=sysconf(_SC_PAGESIZE);
    uint8_t *mapping=mmap(NULL,3*page_size,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(mapping!=MAP_FAILED);
    uint8_t *page=mapping+page_size;
    assert(mprotect(page,page_size,PROT_READ|PROT_WRITE)==0);
    for (unsigned kind=0;kind<2;++kind) {
        FILE *inputs=fopen(argv[1+2*kind],"rb"), *stock=fopen(argv[2+2*kind],"rb");
        assert(inputs && stock);
        uint64_t total=0,guarded=0,valid=0;
        int n;
        while ((n=fgetc(inputs))!=EOF) {
            uint8_t original[64];
            assert(n>=0 && n<=64);
            if (!kind) assert(fgetc(inputs)!=EOF);
            assert(fread(original,1,n,inputs)==(size_t)n);
            uint8_t *data=total%3==0 ? page : total%3==1 ? page+page_size-n : page+17;
            memcpy(data,original,n);
            guarded+=(n!=0 && total%3!=2);
            uint64_t result=UINT64_MAX;
            if (!kind) {
                uint64_t code,mask;
                assert(fread(&code,sizeof code,1,stock)==1 && fread(&mask,sizeof mask,1,stock)==1);
                assert(audit_scan(data,n,&result) && result==code);
                valid+=(code&7)==0;
            } else {
                uint64_t args[4],expected;
                assert(fread(args,sizeof args,1,inputs)==1);
                int status=fgetc(stock);assert(status>=0 && fread(&expected,sizeof expected,1,stock)==1);
                bool ok=audit_views(data,n,args[0],args[1],args[2],args[3],&result);
                assert(ok==(status!=0) && result==(ok ? expected : UINT64_MAX));
                valid+=ok;
            }
            assert(!memcmp(data,original,n));++total;
        }
        assert(fgetc(stock)==EOF && !ferror(stock) && !ferror(inputs));
        printf("%s %"PRIu64" inputs, %"PRIu64" accepted, %"PRIu64" protected-edge inputs, zero allocation attempts\n",
               kind ? "views" : "scan",total,valid,guarded);
        fclose(inputs);fclose(stock);
    }
    assert(munmap(mapping,3*page_size)==0);
}
