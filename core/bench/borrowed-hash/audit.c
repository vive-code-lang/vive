#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, query;
    int denied;
    while (scanf("%" SCNu64 "%" SCNu64 "%d", &n, &query, &denied) == 3) {
        uint64_t digest = 0;
        trace_begin(denied);
        bool ok = vive_probe(n, query, &digest);
        trace_print(ok, digest);
    }
}
