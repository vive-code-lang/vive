#define VIVE_OWNER_TRACE_CAPACITY 128
#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, cap, pivot, extra, mode;
    int denied;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                 &n, &cap, &pivot, &extra, &mode, &denied)==6) {
        uint64_t out[68], result=UINT64_MAX;
        memset(out, 0xff, sizeof(out));
        trace_begin(denied);
        bool ok=vive_exact_trace((uint8_t*)(out+1),66*sizeof(uint64_t),n,cap,pivot,extra,mode,&result);
        assert(!count && out[0]==UINT64_MAX && out[67]==UINT64_MAX);
        printf("%u %"PRIu64" %u",ok,result,attempts);
        if (ok) {
            size_t len=result>>3;
            assert(len<=64);
            for (size_t i=0;i<len+2;++i) printf(" %"PRIu64,out[i+1]);
            for (size_t i=len+3;i<67;++i) assert(out[i]==UINT64_MAX);
        }
        printf(" |");
        for (unsigned i=0;i<n_events;++i)
            printf(" %u:%"PRIu64,events[i].attempt,events[i].head);
        putchar('\n');
    }
}
