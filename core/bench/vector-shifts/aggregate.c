#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t kind, index, other;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64, &kind, &index, &other) == 3) {
        trace_begin(-1);
        uint64_t digest = 0;
        bool ok = vive_aggregate(kind, index, other, &digest);
        trace_print(ok, digest);
    }
}
