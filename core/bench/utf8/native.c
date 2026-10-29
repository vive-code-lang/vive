#define _GNU_SOURCE
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

bool vive_scan(const uint8_t*,size_t,uint64_t*);
bool vive_owned(const uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,uint64_t*);
void audit_begin(int);
unsigned audit_end(void);
int main(int argc,char **argv) {
    assert(argc==3);
    FILE *inputs=fopen(argv[1],"rb"), *oracle=fopen(argv[2],"rb");
    assert(inputs && oracle);
    size_t page_size=sysconf(_SC_PAGESIZE);
    uint8_t *mapping=mmap(NULL,3*page_size,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(mapping!=MAP_FAILED);
    uint8_t *page=mapping+page_size;
    assert(!mprotect(page,page_size,PROT_READ|PROT_WRITE));
    uint64_t cases=0,valid=0,owned=0,refused=0,alloc_refused=0,guarded=0;
    int size;
    while((size=fgetc(inputs))!=EOF) {
        int exercise=fgetc(inputs);
        assert(exercise!=EOF && size<=63);
        size_t n=(size_t)size;
        uint8_t original[64],dst[80],wanted[80];
        uint64_t gold,mask,code=UINT64_MAX;
        assert(fread(original,1,n,inputs)==n && fread(&gold,8,1,oracle)==1 && fread(&mask,8,1,oracle)==1);
        uint8_t *source=cases%3==0?page:cases%3==1?page+page_size-n:page+1;
        memcpy(source,original,n);
        assert(vive_scan(n?source:NULL,n,&code) && code==gold && !memcmp(source,original,n));
        bool utf8=(code&7)==0;
        valid+=utf8;guarded+=n!=0 && cases%3!=2;
        if(exercise) {
            uint64_t index[66];for(size_t j=0;j<=n+1;++j)index[j]=j;
            index[n+2]=UINT64_MAX;
            for(size_t j=0;j<n+3;++j) {
                for(unsigned mode=0;mode<5;++mode) {
                    size_t cap=mode==4 && n ? n-1 : n+1;
                    uint64_t off=mode==0||mode==3||mode==4?0:mode==1?1:UINT64_MAX;
                    int denied=mode==3?0:-1;
                    memset(dst,0xa5,sizeof dst);memcpy(wanted,dst,sizeof dst);
                    uint64_t out=UINT64_MAX;
                    audit_begin(denied);
                    bool ok=vive_owned(n?source:NULL,n,dst,cap,index[j],off,&out);
                    unsigned attempts=audit_end();
                    assert(attempts==(unsigned)(utf8 && n>0));
                    bool success=utf8 && (mode!=3 || n==0) && off<=cap && n<=cap-off;
                    assert(ok==success);
                    if(ok) {
                        unsigned boundary=index[j]<=n && ((mask>>index[j])&1);
                        assert(out==4*n+2*(n==0)+boundary);
                        memcpy(wanted+off,original,n);
                    } else {
                        assert(out==UINT64_MAX);
                        ++refused;
                        alloc_refused+=(utf8 && n && mode==3);
                    }
                    assert(!memcmp(dst,wanted,sizeof dst) && !memcmp(source,original,n));
                    ++owned;
                }
            }
        }
        ++cases;
    }
    assert(fgetc(oracle)==EOF && !ferror(inputs) && !ferror(oracle));
    printf("%"PRIu64" inputs, %"PRIu64" valid, %"PRIu64" protected-edge inputs, %"PRIu64" owned calls, %"PRIu64" refusals, %"PRIu64" allocation denials\n",
           cases,valid,guarded,owned,refused,alloc_refused);
    assert(!munmap(mapping,3*page_size));
    fclose(inputs);fclose(oracle);
}
