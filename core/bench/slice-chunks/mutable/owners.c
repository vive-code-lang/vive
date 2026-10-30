#include "../../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n,width,kind,back,rest,halt,denial;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64
                 " %" SCNu64 " %" SCNu64, &n,&width,&kind,&back,&rest,&halt,&denial) == 7) {
        uint64_t result = 0;
        trace_begin(denial == UINT64_MAX ? -1 : (int)denial);
        bool ok = vive_owner_chunks(n,width,kind,back,rest,halt,&result);
        assert(!count);
        printf("%u %" PRIu64 " %u", ok, result, attempts);
        for (unsigned i=0; i<n_events; ++i)
            printf(" %u:%" PRIu64,events[i].attempt,events[i].head);
        putchar('\n');
    }
}
