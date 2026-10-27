#include <inttypes.h>
#include <stdio.h>
#ifdef TRACE
#include "../owned-vector/owner_trace.h"
#endif
#include "unit.c"

int main(void) {
    uint64_t n, query;
    int fail;
    while (scanf("%" SCNu64 " %" SCNu64 " %d", &n, &query, &fail) == 3) {
#ifdef TRACE
        trace_begin(fail);
#endif
        uint64_t digest = 0;
        bool ok = vive_scheduled(n, query, &digest);
#ifdef TRACE
        trace_print(ok, digest);
#else
        printf("%u %" PRIu64 "\n", ok, digest);
#endif
    }
}
