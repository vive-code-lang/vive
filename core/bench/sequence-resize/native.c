#define VIVE_OWNER_TRACE_CAPACITY 256
#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void){
    uint64_t n,cap,pivot,target,stop,method;
    int denied;
    while(scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                &n,&cap,&pivot,&target,&stop,&method,&denied)==7){
        uint64_t out[258],result=UINT64_MAX;
        memset(out,0xff,sizeof out);
        trace_begin(denied);
        bool ok=vive_resize((uint8_t*)(out+1),256*8,n,cap,pivot,target,stop,method,&result);
        assert(!count && out[0]==UINT64_MAX && out[257]==UINT64_MAX);
        uint64_t visible=ok?result>>32:0;
        assert(visible<=256);
        for(unsigned i=visible;i<256;++i)assert(out[i+1]==UINT64_MAX);
        printf("%d %"PRIu64" %u",ok,result,attempts);
        for(unsigned i=0;i<n_events;++i)printf(" %u,%zu,%"PRIu64,events[i].attempt,events[i].bytes,events[i].head);
        printf(" |");
        for(unsigned i=0;i<visible;++i)printf(" %"PRIu64,out[i+1]);
        putchar('\n');
    }
}
