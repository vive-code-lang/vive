#include "owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, shape, compare, dispose, query, index;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64
                 " %" SCNu64 " %" SCNu64 " %d",
                 &n, &shape, &compare, &dispose, &query, &index, &denied) == 7) {
        uint64_t result = 0;
        trace_begin(denied);
        bool ok = vive_shared_history(n, shape, compare, dispose, query, index, &result);
        trace_print(ok, result);
    }
}
