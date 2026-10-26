#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, index, mode;
    int denial;
    while (scanf("%" SCNu64 "%" SCNu64 "%" SCNu64 "%d", &n, &index, &mode, &denial) == 4) {
        trace_begin(denial);
        uint64_t result = 0;
        bool ok = vive_projections(n, index, mode, &result);
        trace_print(ok, result);
    }
}
