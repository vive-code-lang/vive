#include <inttypes.h>
#include <stdio.h>
#ifdef AUDIT
#define VIVE_OWNER_TRACE_CAPACITY 256
#include "../owned-vector/owner_trace.h"
#include "observed.c"
#else
#include "unit.c"
#endif
int main(void) {
    uint64_t n,m,a,b,c,d,mode,same,result;int deny;
    while(scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                &n,&m,&a,&b,&c,&d,&mode,&same,&deny)==9) {
#ifdef AUDIT
        trace_begin(deny);entered=inspected=moved=expected_success=0;
#endif
        result=0;bool ok=vive_ranges(n,m,a,b,c,d,mode,same,&result);
#ifdef AUDIT
        printf("%u %u %u %u|",entered,expected_success,moved,inspected);trace_print(ok,result);
#else
        printf("%u %"PRIu64"\n",ok,result);
#endif
    }
}
