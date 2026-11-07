#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t length, shape, fail_call, fail_equal, fail_settle;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &length, &shape, &fail_call, &fail_equal, &fail_settle, &denied) == 6) {
        uint64_t digest = 0;
        trace_begin(denied);
#ifdef ADJACENT
        bool ok = vive_owners(length, shape, fail_call, fail_settle, &digest);
#else
        bool ok = vive_owners(length, shape, fail_call, fail_equal, fail_settle, &digest);
#endif
        trace_print(ok, digest);
    }
}
