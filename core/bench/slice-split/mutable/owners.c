#include "../../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t a[7];
    while (scanf("%" SCNu64, a) == 1) {
        for (size_t i = 1; i < 7; ++i) assert(scanf("%" SCNu64, a + i) == 1);
        trace_begin(a[6] == UINT64_MAX ? -1 : (int)a[6]);
        uint64_t result = 0;
        bool ok = vive_owner_split(a[0], a[1], a[2], a[3], a[4], a[5], &result);
        assert(!count);
        printf("%u %" PRIu64 " %u", ok, result, attempts);
        for (unsigned i = 0; i < n_events; ++i) printf(" %u:%" PRIu64, events[i].attempt, events[i].head);
        putchar('\n');
    }
}
