#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n,m,first,stop,halt,mode;int denied;
    while(scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                &n,&m,&first,&stop,&halt,&mode,&denied)==7) {
        size_t len=n+m+2;
        uint64_t *image=malloc(len*8), result=0;
        assert(image);memset(image,0xff,len*8);
        trace_begin(denied);
        bool ok=vive_clone_case((uint8_t*)image,len*8,n,m,first,stop,halt,mode,&result);
        assert(count==0);
        printf("%u %"PRIu64" %u |",ok,result,attempts);
        if(ok) for(size_t i=0;i<len;++i) printf(" %"PRIu64,image[i]);
        printf(" |");
        for(unsigned i=0;i<n_events;++i) printf(" %u:%"PRIu64,events[i].attempt,events[i].head);
        putchar('\n');
        free(image);
    }
}
