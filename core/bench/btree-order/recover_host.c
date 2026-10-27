#include <inttypes.h>
#include <stdio.h>
#ifdef TRACE
#include "../owned-vector/owner_trace.h"
#endif
#include "unit.c"

int main(void) {
    uint64_t n,q,mode,shape;
    int deny;
    while (scanf("%" SCNu64 "%" SCNu64 "%" SCNu64 "%" SCNu64 "%d", &n,&q,&mode,&shape,&deny)==5) {
        uint64_t result=0;
#ifdef TRACE
        trace_begin(deny);
#endif
        bool ok=vive_entry_probe(n,q,mode,shape,&result);
#ifdef TRACE
        trace_print(ok,result);
#else
        printf("%d %" PRIu64 "\n",ok,result);
#endif
    }
}
