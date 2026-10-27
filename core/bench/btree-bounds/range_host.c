#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
#ifdef TRACE
#include "../owned-vector/owner_trace.h"
#endif
#include "unit.c"

int main(void) {
    uint64_t x[9];
    int deny;
    while (scanf("%" SCNu64, x)==1) {
        for (int i=1;i<9;++i)
            if (scanf("%" SCNu64,x+i)!=1) return 2;
        if (scanf("%d",&deny)!=1) return 2;
#ifdef TRACE
        trace_begin(deny);
#endif
        uint64_t h=0;
        bool ok=vive_range(x[0],x[1],x[2],x[3],x[4],x[5],x[6],x[7],x[8],&h);
#ifdef TRACE
        trace_print(ok,h);
#else
        printf("%u %" PRIu64 "\n",ok,h);
#endif
    }
}
