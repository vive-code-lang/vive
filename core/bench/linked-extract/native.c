#include "../owned-vector/owner_trace.h"
#include "unit.c"

enum { max_events = 80 };

int main(void) {
    uint64_t n, layout, mask, halt, limit;
    int denial;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                 &n, &layout, &mask, &halt, &limit, &denial) == 6) {
        uint64_t image[max_events+2], result = UINT64_MAX;
        memset(image, 0xff, sizeof image);
        trace_begin(denial);
        bool ok = vive_extract_case((uint8_t *)(image+1), max_events*8, n, layout, mask, halt, limit, &result);
        assert(!count && image[0] == UINT64_MAX && image[max_events+1] == UINT64_MAX);
        size_t length = 0;
        while (length < max_events && image[length+1] != UINT64_MAX) ++length;
        assert(ok ? result == length : result == UINT64_MAX);
        for (size_t i = length+1; i <= max_events; ++i) assert(image[i] == UINT64_MAX);
        printf("%u %u", attempts, ok);
        for (size_t i = 0; i < length; ++i) printf(" %"PRIu64, image[i+1]);
        printf(" |");
        for (unsigned i = 0; i < n_events; ++i) printf(" %u:%"PRIu64, events[i].attempt, events[i].head);
        putchar('\n');
    }
}
