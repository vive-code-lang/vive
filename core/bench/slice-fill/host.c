#include "../owned-vector/owner_trace.h"
#ifdef AUDIT
#include "observe.inc"
#endif
#include "unit.c"

int main(void) {
    uint64_t n,first,stop,value,limit,h;
    int denied;
    while(scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                &n,&first,&stop,&value,&limit,&denied)==6) {
        trace_begin(denied);
        h=0;
#ifdef AUDIT
        snapshots=0;
#endif
#ifdef WORDS
        bool ok=vive_fill(n,first,stop,value,&h);
#else
        bool ok=vive_fill(n,first,stop,value,limit,&h);
#endif
        trace_print(ok,h);
#ifdef AUDIT
        assert(snapshots==(ok?2u:0u));
        printf("%u|",snapshots);
        if(ok)for(size_t i=0;i<n;++i)printf(" %u,%"PRIu64,after[i].id,after[i].tag);
        putchar('\n');
#endif
    }
}
