#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n,first,stop,value,limit,h;
    int denied;
    while(scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                &n,&first,&stop,&value,&limit,&denied)==6) {
        trace_begin(denied);
        h=0;
#ifdef WORDS
        bool ok=vive_fill(n,first,stop,value,&h);
#else
        bool ok=vive_fill(n,first,stop,value,limit,&h);
#endif
        trace_print(ok,h);
    }
}
