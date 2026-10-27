#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#ifdef TRACE
#include "../owned-vector/owner_trace.h"
#endif
#include "unit.c"

int main(void) {
    uint64_t n,mode,prune,query,flags;
    int deny;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n,&mode,&prune,&query,&flags,&deny)==6) {
        uint64_t out=0;
#ifdef TRACE
        trace_begin(deny);
#endif
#ifdef SET
        bool ok=vive_bound(n,mode,query,flags,&out);
#elif defined(BUILD_ONLY)
        bool ok=vive_bound(n,mode,prune,&out);
#else
        bool ok=vive_bound(n,mode,prune,query,flags,&out);
#endif
#ifdef TRACE
        trace_print(ok,out);
#else
        printf("%u %" PRIu64 "\n",ok,out);
#endif
    }
}
