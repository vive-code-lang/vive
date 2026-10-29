#define VIVE_OWNER_TRACE_CAPACITY 1024
#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    unsigned n,pivot,mode,bytes;
    int denied;
    uint64_t needle;
    while(scanf("%u %u %"SCNu64" %u %u %d",&n,&pivot,&needle,&mode,&bytes,&denied)==6) {
        uint64_t trace[66],answer=UINT64_MAX;
        memset(trace,0xff,sizeof trace);
        assert(bytes<=64*8);
        trace_begin(denied);
        bool ok=vive_by_trace((uint8_t*)(trace+1),bytes,n,pivot,needle,mode,&answer);
        assert(!count && trace[0]==UINT64_MAX && trace[65]==UINT64_MAX);
        uint64_t visible=0;
        while(visible<64 && trace[1+visible]!=UINT64_MAX)++visible;
        for(unsigned i=visible;i<64;++i)assert(trace[1+i]==UINT64_MAX);
        printf("%d %"PRIu64" %u %u",ok,answer,attempts,n_events);
        for(unsigned i=0;i<n_events;++i)printf(" %u,%zu,%"PRIu64,events[i].attempt,events[i].bytes,events[i].head);
        printf(" |");
        for(uint64_t i=0;i<visible;++i)printf(" %"PRIu64,trace[i+1]);
        putchar('\n');
    }
}
