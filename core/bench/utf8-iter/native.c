#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(int argc, char **argv) {
    assert(argc == 3);
    FILE *inputs = fopen(argv[1],"rb"), *oracle = fopen(argv[2],"rb");
    assert(inputs && oracle);
    unsigned long cases=0, entries=0, denials=0, normal_allocations=0;
    int size;
    while ((size=fgetc(inputs)) != EOF) {
        uint8_t args[4], data[64], original[64], items[1024], out[1024];
        assert(size <= 64 && fread(args,1,4,inputs)==4 && fread(data,1,size,inputs)==(size_t)size);
        memcpy(original,data,size);
        int state=fgetc(oracle), nitems=fgetc(oracle);
        assert(state>=0 && nitems>=0 && nitems<=64 && fread(items,16,nitems,oracle)==(size_t)nitems);
        const bool alloc=state!=0 && size;
        for (int denied=-1; denied <= (cases%191==0 ? 0 : -1); ++denied) {
            trace_begin(denied);
            memset(out,0xa5,sizeof out);
            uint64_t n=UINT64_MAX;
            bool ok=vive_iterate(size?data:NULL,size,out,sizeof out,args[0],args[1],args[2],args[3],&n);
            bool expected=state==2 && !(alloc && denied==0);
            assert(ok==expected && attempts==(unsigned)alloc && count==0 && !memcmp(data,original,size));
            if (ok) assert(n==(uint64_t)nitems && !memcmp(out,items,16*n));
            else assert(n==UINT64_MAX);
            for (size_t i=(ok ? (size_t)nitems*16 : 0); i<sizeof out; ++i) assert(out[i]==0xa5);
            denials += alloc && denied==0;
            normal_allocations += alloc && denied<0;
        }
        ++cases; entries += nitems;
    }
    assert(fgetc(oracle)==EOF && !ferror(oracle) && !ferror(inputs));
    printf("%lu normal cases, %lu exact (index,value) records, %lu constructed owners, %lu denied allocations\n",
           cases,entries,normal_allocations,denials);
    fclose(inputs);fclose(oracle);
}
