#define VIVE_OWNER_TRACE_CAPACITY 16384
#include "owner_trace.h"
#include "pristine.c"

int main(void) {
    uint64_t n, q, shape, reverse, result;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n, &q, &shape, &reverse, &denied) == 5) {
        trace_begin(denied);
        result = 0;
        bool ok = vive_btree_work(n, q, shape, reverse, &result);
        trace_print(ok, result);
    }
    return 0;
}
