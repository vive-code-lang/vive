#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t logical, first, size, child, child_size, index, width;
    char hex[2049];
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %2048s",
                 &logical,&first,&size,&child,&child_size,&index,&width,hex)==8) {
        uint8_t raw[1024];
        size_t raw_len=hex[0]=='-' ? 0 : strlen(hex)/2;
        for (size_t i=0;i<raw_len;++i) {
            unsigned octet; assert(sscanf(hex+2*i,"%2x",&octet)==1); raw[i]=(uint8_t)octet;
        }
        uint64_t result=UINT64_MAX;
        trace_begin(-1);
        bool ok=vive_projected(raw,raw_len,logical,first,size,child,child_size,index,width,&result);
        assert(count==0 && attempts==1 && n_events==0);
        if (!ok) assert(result==UINT64_MAX);
        printf("%u %" PRIu64 "\n",ok,result);
    }
}
