#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, mask, fault;
    int denied;
    while (scanf("%" SCNu64 "%" SCNu64 "%" SCNu64 "%d", &n, &mask, &fault, &denied) == 4) {
        trace_begin(denied);
        uint64_t result = 0;
        bool ok = vive_walk(n, mask, fault, &result);
        trace_print(ok, result);
    }
}
