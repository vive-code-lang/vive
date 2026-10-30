#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, first, end, a, b, c, d, kind, halt, deny_at;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64
                 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                 &n, &first, &end, &a, &b, &c, &d, &kind, &halt, &deny_at) == 10) {
        uint64_t result = 0;
        trace_begin(deny_at == UINT64_MAX ? -1 : (int)deny_at);
        bool ok = vive_range_case(n, first, end, a, b, c, d, kind, halt, &result);
        assert(!count);
        printf("%u %" PRIu64 " %u", ok, result, attempts);
        for (unsigned i=0; i<n_events; ++i)
            printf(" %u:%" PRIu64, events[i].attempt, events[i].head);
        putchar('\n');
    }
}
