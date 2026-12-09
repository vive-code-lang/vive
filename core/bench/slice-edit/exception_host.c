#include "../owned-vector/owner_trace.h"
#include "fault.c"

int main(void) {
    const uint64_t indices[] = {0, 1, 8, 2};
    for (unsigned kind=0; kind<3; ++kind)
    for (unsigned k=0; k<4; ++k) {
        uint64_t result=UINT64_MAX;
        trace_begin(-1);
        bool ok=vive_fault_case(kind, indices[k], &result);
        assert(ok == (k != 1));
        assert(result == (k == 0 || (k == 3 && kind != 1) ? 1 : k == 1 ? UINT64_MAX : 0));
        assert(!count && n_events == 4);
        if (kind == 2 && !ok)
            assert(events[0].head == 3 && events[1].head == 2 && events[2].head == 1 && events[3].head == 4);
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
