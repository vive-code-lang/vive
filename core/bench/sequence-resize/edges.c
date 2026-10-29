#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    for (uint64_t mode = 0; mode < 5; ++mode) {
        trace_begin(-1);
        uint64_t result = UINT64_MAX;
        assert(vive_edges(mode, &result));
        assert(result == ((UINT64_C(600) << 32) | (mode == 3 ? 880 : 0)));
        assert(!count);
        unsigned seed = 0, offered = 0;
        for (unsigned i = 0; i < n_events; ++i) {
            seed += events[i].head == 600;
            offered += events[i].head == 880;
        }
        assert(seed == 1 && offered == (mode == 1 || mode == 3));
        printf("%"PRIu64" %"PRIu64" %u %u\n", mode, result, seed, offered);
    }
}
