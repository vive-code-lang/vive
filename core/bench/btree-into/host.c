#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#ifdef TRACE
#include "../owned-vector/owner_trace.h"
#endif
#include "unit.c"

int main(void) {
    uint64_t n, order, prune, mask, limit, retry, result;
    int deny;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64
                 " %" SCNu64 " %d", &n, &order, &prune, &mask, &limit, &retry, &deny) == 7) {
#ifdef TRACE
        trace_begin(deny);
#endif
        result = 0;
#ifdef PENDING
        bool ok = vive_into(n, order, &result);
#elif defined(TAGGED)
        bool ok = vive_into(n, order, mask, limit, &result);
#elif defined(BASE)
        bool ok = vive_into(n, order, prune, &result);
#else
        bool ok = vive_into(n, order, prune, mask, limit, retry, &result);
#endif
#ifdef TRACE
        trace_print(ok, result);
#else
        printf("%u %" PRIu64 "\n", ok, result);
#endif
    }
}
