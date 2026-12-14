#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t kind, index, other;
    int deny;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %d", &kind, &index, &other, &deny) == 4) {
        trace_begin(deny);
        uint64_t digest = 0;
        bool ok = vive_aggregate(kind, index, other, &digest);
        trace_print(ok, digest);
    }
}
