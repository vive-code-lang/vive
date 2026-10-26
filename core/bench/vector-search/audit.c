#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, first, end, query, mode;
    int denied;
    while (scanf("%" SCNu64 "%" SCNu64 "%" SCNu64 "%" SCNu64 "%" SCNu64 "%d",
                 &n, &first, &end, &query, &mode, &denied) == 6) {
        trace_begin(denied);
        uint64_t digest = 0;
        bool ok = vive_probe(n, first, end, query, mode, &digest);
        trace_print(ok, digest);
    }
}
