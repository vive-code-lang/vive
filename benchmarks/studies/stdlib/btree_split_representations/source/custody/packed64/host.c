#define VIVE_OWNER_TRACE_CAPACITY 16384
#include "owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n,q,shape,rev;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d", &n,&q,&shape,&rev,&denied)==5) {
        trace_begin(denied);
        expected_count = n;
        active = reverting = forward = restored = inserted = whole_upper = whole_lower = old_boundary = 0;
        original_count = boundary_low = boundary_high = 0;
        first_move = split_begin = split_end = UINT64_MAX;
        uint64_t digest = 0;
        bool ok = vive_btree_work(n,q,shape,rev,&digest);
        assert(!active);
        printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %u %u %u %u %u %u %" PRIu64 " %" PRIu64 "|",
               split_begin, split_end, first_move, original_count, forward, restored, inserted,
               whole_lower, whole_upper, old_boundary, boundary_low, boundary_high);
        trace_print(ok,digest);
    }
}
