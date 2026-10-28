#include <inttypes.h>
#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t reserve, n, holes, mode, bound;
    int deny;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                 &reserve, &n, &holes, &mode, &bound, &deny) == 6) {
        trace_begin(deny);
        uint64_t digest = 0;
        bool ok = vive_resize_trace(reserve, n, holes, mode, bound, &digest);
        trace_print(ok, digest);
    }
}
