#include <inttypes.h>
#include <stdio.h>
#ifdef AUDIT
#define VIVE_OWNER_TRACE_CAPACITY 512
#include "../owned-vector/owner_trace.h"
#include "observed.c"
#else
#include "unit.c"
#endif

int main(void) {
    uint64_t cap,n,salt,pred,limit,change,report;
    int denied;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                 &cap,&n,&salt,&pred,&limit,&change,&report,&denied)==8) {
        uint64_t result=0;
#ifdef AUDIT
        trace_begin(denied);
        filter_begin(n,salt,pred,limit,change);
#endif
        bool ok=vive_map_filter(cap,n,salt,pred,limit,change,report,&result);
#ifdef AUDIT
        filter_print();
        trace_print(ok,result);
#else
        printf("%u %"PRIu64"\n",ok,result);
#endif
    }
}
