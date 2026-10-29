#define VIVE_OWNER_TRACE_CAPACITY 256
#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n,cap,first,stop,interrupt;
    int deny;
    while(scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                &n,&cap,&first,&stop,&interrupt,&deny)==6){
        uint64_t out[130],result=UINT64_MAX;
        memset(out,0xff,sizeof(out));
        trace_begin(deny);
        bool ok=vive_within((uint8_t*)(out+1),128*8,n,cap,first,stop,interrupt,&result);
        assert(!count && out[0]==UINT64_MAX && out[129]==UINT64_MAX);
        size_t length=ok?result>>32:0;
        assert(length<=128);
        for(size_t i=length;i<128;++i)assert(out[i+1]==UINT64_MAX);
        printf("%u %"PRIu64" %u",ok,result,attempts);
        for(unsigned i=0;i<n_events;++i)printf(" %u:%"PRIu64,events[i].attempt,events[i].head);
        printf(" |");
        for(size_t i=0;i<length;++i)printf(" %"PRIu64,out[i+1]);
        putchar('\n');
    }
}
