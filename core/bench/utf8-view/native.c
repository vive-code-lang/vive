#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(int argc,char **argv) {
    assert(argc==3);
    FILE *input=fopen(argv[1],"rb"),*oracle=fopen(argv[2],"rb");
    assert(input && oracle);
    int n;unsigned calls=0,denials=0,allocations=0;
    while((n=fgetc(input))!=EOF) {
        uint8_t bytes[128];uint64_t args[4],expected;
        assert(n<=128 && fread(bytes,1,n,input)==(size_t)n && fread(args,sizeof args,1,input)==1);
        int valid=fgetc(oracle); assert(valid>=0 && fread(&expected,sizeof expected,1,oracle)==1);
        for(int denied=-1;denied<=0;++denied) {
            trace_begin(denied);uint64_t out=UINT64_MAX;
            bool ok=vive_views(n?bytes:NULL,n,args[0],args[1],args[2],args[3],&out);
            bool alloc=valid && n, success=valid && !(alloc && denied==0);
            assert(count==0 && attempts==(unsigned)alloc && ok==success && out==(success?expected:UINT64_MAX));
            ++calls;denials+=alloc && denied==0;allocations+=alloc && denied<0;
        }
    }
    assert(fgetc(oracle)==EOF && !ferror(oracle) && !ferror(input));
    printf("%u native queries, %u original nonempty strings, %u refused allocations; all view operations allocation-free\n",calls,allocations,denials);
    fclose(input);fclose(oracle);
}
