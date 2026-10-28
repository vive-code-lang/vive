#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t initial,n,front,minimum,fit,report;
    int deny;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                 &initial,&n,&front,&minimum,&fit,&report,&deny) == 7) {
        uint64_t value=0;
        trace_begin(deny);
        bool ok=vive_shrink_trace(initial,n,front,minimum,fit,report,&value);
        trace_print(ok,value);
    }
}
