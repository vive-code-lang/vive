#define VIVE_OWNER_TRACE_CAPACITY 256
#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    unsigned cap,n,salt,limit,mode,change;
    int denied;
    while(scanf("%u %u %u %u %u %u %d",&cap,&n,&salt,&limit,&mode,&change,&denied)==7) {
        uint64_t out[130],seen=UINT64_MAX;
        assert(n<=64);
        memset(out,0xff,sizeof out);
        trace_begin(denied);
        bool ok=vive_edited((uint8_t*)(out+1),16*n,cap,n,salt,limit,mode,change,&seen);
        assert(count==0 && out[0]==UINT64_MAX && out[1+2*n]==UINT64_MAX);
        printf("%u %"PRIu64" %u",ok,seen,attempts);
        for(unsigned i=0;i<n_events;++i)printf(" %u,%zu,%"PRIu64,events[i].attempt,events[i].bytes,events[i].head);
        printf(" |");
        for(unsigned i=0;i<2*n;++i)printf(" %"PRIu64,out[i+1]);
        putchar('\n');
    }
}
