#include "../owned-vector/owner_trace.h"
#include "fault.c"

int main(void) {
    const uint64_t indices[] = {0, 1, 8, 2};
    for (unsigned sparse=0; sparse<2; ++sparse)
    for (unsigned k=0; k<4; ++k) {
        uint64_t result=UINT64_MAX;
        trace_begin(-1);
        bool ok=vive_fault_case(sparse, indices[k], &result);
        assert(ok == (k != 1));
        assert(result == (k == 0 || (k == 3 && !sparse) ? 1 : k == 1 ? UINT64_MAX : 0));
        assert(!count && n_events == 4);
        unsigned released=0;
        printf("%u %" PRIu64, ok, result);
        for (unsigned j=0; j<n_events; ++j) {
            uint64_t tag=events[j].head;
            assert(tag >= 1 && tag <= 4 && !(released & (1u << tag)));
            released |= (1u << tag);
            printf(" %" PRIu64, tag);
        }
        putchar('\n');
    }
}
