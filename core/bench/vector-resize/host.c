#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#ifdef OBSERVE
#include "../owned-vector/owner_trace.h"
#endif
#include "unit.c"

int main(void) {
    uint64_t n, cap, target, stop, extra;
    int deny;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n, &cap, &target, &stop, &extra, &deny) == 6) {
        uint64_t result = 0;
#ifdef OBSERVE
        trace_begin(deny);
#endif
        bool ok = vive_resize(n, cap, target, stop, extra, &result);
#ifdef OBSERVE
        trace_print(ok, result);
#else
        printf("%u %" PRIu64 "\n", ok, result);
#endif
    }
}
